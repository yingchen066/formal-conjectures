/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Least modulus distinguishing $n!$ from smaller factorials

For a natural number $n$, $a(n)$ is the least integer $m > 1$ such that
$k! \equiv n! \pmod{m}$ holds for no integer $k$ with $0 < k < n$.
Except for $n = 4$ ($a(4) = 4$) and $n = 6$ ($a(6) = 9$), it is conjectured
that $a(n)$ is always prime and satisfies $a(n) \le 2n$ (equivalently, for all
$n > 6$, $a(n)$ is prime and $a(n) < 2n$).

*References:*
- [A210642](https://oeis.org/A210642)
-/

@[expose] public section

namespace OeisA210642

/--
For a natural number $n$, $a(n)$ is the least integer $m > 1$ such that
$k! \equiv n! \pmod{m}$ holds for no integer $k$ with $0 < k < n$.
-/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 < m ∧ ∀ k, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD m])}

/--
Characterization of $a(n) = m$ by validity at $m$ and existence of colliding smaller factorials
for every modulus $1 < d < m$.
-/
@[category API, AMS 11]
theorem a_eq_of_valid_of_forall_lt {n m : ℕ}
    (hm1 : 1 < m)
    (hvalid : ∀ k, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD m]))
    (hmin : ∀ d, 1 < d → d < m → ∃ k, 0 < k ∧ k < n ∧ k.factorial ≡ n.factorial [MOD d]) :
    a n = m := by
  have hne :
      {m : ℕ | 1 < m ∧ ∀ k, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD m])}.Nonempty := by
    refine ⟨n.factorial + 2, ⟨by have := Nat.factorial_pos n; omega, ?_⟩⟩
    intro k hk0 hkn hmod
    have hpos : 0 < k.factorial := Nat.factorial_pos k
    have h2 : 2 * k.factorial ≤ (k + 1) * k.factorial :=
      Nat.mul_le_mul_right k.factorial (by omega : 2 ≤ k + 1)
    have hsucc : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have hle : (k + 1).factorial ≤ n.factorial := Nat.factorial_le (by omega : k + 1 ≤ n)
    have heq : k.factorial % (n.factorial + 2) = n.factorial % (n.factorial + 2) := hmod
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
    omega
  apply le_antisymm
  · exact Nat.sInf_le ⟨hm1, hvalid⟩
  · have hmem := Nat.sInf_mem hne
    by_contra hlt
    obtain ⟨k, hk0, hkn, hmod⟩ := hmin (a n) hmem.1 (Nat.lt_of_not_le hlt)
    exact hmem.2 k hk0 hkn hmod

/-- Sanity check: $a(1) = 2$. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by
  apply a_eq_of_valid_of_forall_lt (by decide)
  · omega
  · omega

/-- Sanity check: $a(2) = 2$. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by
  apply a_eq_of_valid_of_forall_lt (by decide)
  · rintro (_ | _ | _)
    · omega
    · decide
    · omega
  · omega

/-- Sanity check: $a(3) = 3$. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by
  apply a_eq_of_valid_of_forall_lt (by decide)
  · rintro (_ | _ | _ | _)
    · omega
    · decide
    · decide
    · omega
  · rintro (_ | _ | _ | _)
    · omega
    · omega
    · exact fun _ _ => ⟨2, by decide, by decide, by decide⟩
    · omega

/--
The two composite exceptional values $a(4) = 4$ and $a(6) = 9$ in the sequence.
-/
@[category research solved, AMS 11]
theorem a_exceptions : a 4 = 4 ∧ a 6 = 9 := by
  sorry

/--
Universal sharp lower bound: $n \le a(n)$ holds for every natural number $n$.
-/
@[category research solved, AMS 11]
theorem le_a (n : ℕ) : n ≤ a n := by
  sorry

/--
Exact diagonal characterization: for every $n \ne 4$, $a(n) = n$ if and only if $n$ is prime.
-/
@[category research solved, AMS 11]
theorem a_eq_self_iff_prime {n : ℕ} (hn : n ≠ 4) : a n = n ↔ n.Prime := by
  sorry

/--
Composite exclusion on $[2, 2n]$: for all $n \ge 7$, every composite $m$ with $2 \le m < 2n$
divides $(n - 1)!$, and for composite $n \ge 7$ the endpoint $2n$ also divides $(n - 1)!$.
-/
@[category research solved, AMS 11]
theorem composite_window_dvd_factorial_pred {n : ℕ} (hn : 7 ≤ n) :
    (∀ m, 2 ≤ m → m < 2 * n → ¬ m.Prime → m ∣ (n - 1).factorial) ∧
    (¬ n.Prime → 2 * n ∣ (n - 1).factorial) := by
  sorry

/--
Endpoint exclusion: $a(n) \ne 2n$ for every integer $n \ge 2$.
-/
@[category research solved, AMS 11]
theorem a_ne_two_mul {n : ℕ} (hn : 2 ≤ n) : a n ≠ 2 * n := by
  sorry

/--
Equivalent reduction of the conjecture: for every $n > 6$, the upper bound $a(n) \le 2n$ is
equivalent to $a(n)$ being prime and satisfying $n \le a(n) < 2n$.
-/
@[category research solved, AMS 11]
theorem prime_and_lt_two_mul_iff_le_two_mul {n : ℕ} (hn : 6 < n) :
    ((a n).Prime ∧ n ≤ a n ∧ a n < 2 * n) ↔ a n ≤ 2 * n := by
  sorry

/--
It is conjectured that except for $n = 4$ and $n = 6$, $a(n)$ is prime and $a(n) \le 2n$ for
every positive integer $n$.
-/
@[category research open, AMS 11]
theorem conjecture :
    ∀ n : ℕ, 0 < n → n ≠ 4 → n ≠ 6 → (a n).Prime ∧ a n ≤ 2 * n := by
  sorry

/--
Equivalent formulation for $n > 6$: for all $n > 6$, $a(n)$ is prime and strictly less than $2n$.
-/
@[category research open, AMS 11]
theorem conjecture.variants.gt_six :
    ∀ n : ℕ, 6 < n → (a n).Prime ∧ a n < 2 * n := by
  sorry

end OeisA210642
