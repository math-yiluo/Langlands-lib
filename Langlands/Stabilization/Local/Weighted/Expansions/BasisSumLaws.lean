import Langlands.Stabilization.Local.Weighted.Expansions.BasisSum

/-! # Regrouping the root basis sum by integral lattice -/

open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v

/-- Unordered bases recover the classes, and selecting a lattice is compatible with
restriction. A base spanning all roots integrally gives the greatest class. -/
def BasisPartitionStatement : Prop :=
  ∀ (I : Type) (S : Finset (I → ℤ)) (n : ℕ),
    (∀ J, J ∈ classes S n ↔ (basesIn S n J).Nonempty) ∧
    (∀ B ∈ rootBases S n, B.card = n) ∧
    (∀ J K, K ≤ J → basesIn (rootsIn S J) n K = basesIn S n K) ∧
    (∀ B ∈ rootBases S n, (∀ α ∈ S, α ∈ rootLattice B) →
      IsGreatest (classes S n : Set (Submodule ℤ (I → ℤ))) (rootLattice B))

/-- The signed volumes at zero, on the empty set and after negation. -/
def BasisWeightStatement : Prop :=
  ∀ (I : Type) (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (χ : (I → ℤ) → Module.Dual ℝ E) (ρ : (I → ℤ) → E),
    basisWeight χ ρ ∅ = 1 ∧
    (∀ (B : Finset (I → ℤ)) (α : I → ℤ), α ∈ B → ρ α = 0 → basisWeight χ ρ B = 0) ∧
    (∀ B, basisWeight χ (-ρ) B = (-1 : ℝ) ^ B.card * basisWeight χ ρ B)

/-- Regrouping, membership, rank zero and the sign in the inverse expansion. -/
def BasisRegroupingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (n : ℕ),
    (∀ b, (∑ J ∈ classes S n, classSum F S n J b) = basisSum F S n b ∧
      (∀ J, germ F I (classSum F S n J b) ∈ U F S n J ∧
        germ F I (inverseClassSum F S n J b) ∈ U F S n J) ∧
      (∀ J K, K ≤ J → classSum F (rootsIn S J) n K b = classSum F S n K b)) ∧
    (∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (χ : (I → ℤ) → Module.Dual ℝ E) (ρ : (I → ℤ) → E),
      classSum F S 0 ⊥ (basisWeight χ ρ) = 1 ∧
      (∀ J, inverseClassSum F S n J (basisWeight χ ρ) = classSum F S n J (basisWeight χ (-ρ))) ∧
      (∑ J ∈ classes S n, classSum F S n J (basisWeight χ (-ρ))) =
        ((-1 : ℂ) ^ n) • basisSum F S n (basisWeight χ ρ))

/-- The finite sum calculations for II.3.1–2. -/
def BasisSumLawsStatement : Prop :=
  BasisPartitionStatement ∧ BasisWeightStatement.{v} ∧ BasisRegroupingStatement.{u,v}

end Langlands.Stabilization.Local.Weighted.Expansions
