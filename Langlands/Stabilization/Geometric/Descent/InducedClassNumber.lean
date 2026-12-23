import Langlands.Stabilization.Geometric.Descent.CentralUnits

/-! # Finite class sets for the induced central torus -/

open CategoryTheory _root_.AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme Global Global.AdelicGroupPoints

/-- Finitely many families suffice modulo rational translations and local compact
subgroups at all finite places. Only families with finite support are needed. -/
def InducedClassNumberStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (Z : CommGroupScheme (Spec (CommRingCat.of F))),
    IsInducedTorus Z →
    ∃ B : Finset (∀ v, PlaceGroupPoints F Z.toGrp v),
      (∀ b ∈ B, ∀ᶠ v in cofinite, b v = 1) ∧
      ∀ z : ∀ v, PlaceGroupPoints F Z.toGrp v, (∀ᶠ v in cofinite, z v = 1) →
        ∃ b ∈ B, ∃ a : rationalPoints Z.toGrp, ∀ v : FinitePlace F,
          ∃ U : Subgroup (FinitePlaceGroupPoints F Z.toGrp v),
            IsCompact (U : Set (FinitePlaceGroupPoints F Z.toGrp v)) ∧
            localSection a (.inr v) * b (.inr v) * (z (.inr v))⁻¹ ∈ U

end Langlands.Stabilization.Geometric.Descent
