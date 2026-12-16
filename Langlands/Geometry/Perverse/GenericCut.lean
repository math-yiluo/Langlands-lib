import Langlands.Geometry.Perverse.OpenClosedCut

/-! # Reduction of middle truncation to a nonempty open -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.Geometry.Perverse

/-- For a complex on a nonempty reduced scheme, find one nonempty open where
its restriction admits a cut at the given degree. -/
def GenericCutStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) [AlgebraicGeometry.IsReduced X] [Nonempty X]
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a],
  ∀ (K : Db ℓ X) (n : ℤ), ∃ U : X.Opens, (U : Set X).Nonempty ∧
    HasMiddleCutFor ℓ ((pull ℓ U.ι).obj K) n

/-- The nonempty-open problem suffices on reduced schemes, without an
irreducibility or reducedness hypothesis in the conclusion. -/
def GenericReductionStatement : Prop :=
  GenericCutStatement.{u} → MiddleTruncationStatement.{u}

end Langlands.Geometry.Perverse
