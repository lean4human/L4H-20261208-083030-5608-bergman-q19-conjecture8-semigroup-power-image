import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-- The product of the `k + 1` entries, using the semigroup multiplication. -/
def BergmanQ19Conjecture8.positiveProduct {S : Type*} [Mul S] :
    (k : ℕ) → (Fin (k + 1) → S) → S
  | 0, xs => xs 0
  | k + 1, xs => xs 0 * BergmanQ19Conjecture8.positiveProduct k (fun i => xs i.succ)

/-- The power with `k + 1` factors all equal to `x`. -/
def BergmanQ19Conjecture8.positivePower {S : Type*} [Mul S] (x : S) (k : ℕ) : S :=
  BergmanQ19Conjecture8.positiveProduct k (fun _ => x)

/-- A single positive length at which every product equals the absorbing zero. -/
def BergmanQ19Conjecture8.Nilpotent (S : Type*) [SemigroupWithZero S] : Prop :=
  ∃ k : ℕ, ∀ xs : Fin (k + 1) → S, BergmanQ19Conjecture8.positiveProduct k xs = 0

/-- The distinct nonzero powers with `k + 1` factors, counted by their values in `S`. -/
def BergmanQ19Conjecture8.NonzeroPowers (S : Type*) [SemigroupWithZero S] (k : ℕ) :=
  {y : S // y ≠ 0 ∧ ∃ x : S, BergmanQ19Conjecture8.positivePower x k = y}

/-- Bergman, *Thoughts on Eggert's Conjecture*, Question 19 for Conjecture 8. -/
def wishpool_target_prop : Prop :=
  ∀ (S : Type*) [SemigroupWithZero S] [Finite S],
    BergmanQ19Conjecture8.Nilpotent S →
    ∀ n : ℕ, 0 < n →
      n * Nat.card (BergmanQ19Conjecture8.NonzeroPowers S (n - 1)) ≤
        Nat.card {x : S // x ≠ 0}
