import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.SemistableCurve
import Langlands.AlgebraicGeometry.Picard.ValuationBaseNormality
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import WeilConjectures.AlgebraicGeometry.Curve

/-! # Normal semistable models of pointed curves of genus zero -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Semistable reduction in genus zero (Stacks Project, Semistable Reduction, Section 15,
tag 0CDK). Let `R` be a discrete valuation ring with fraction field `K` and let
`c : C ⟶ Spec K` be a smooth proper geometrically connected curve of genus zero with a
`K`-rational point. Then `C` is the generic fibre of a normal semistable curve `X` over `R`
(in the Stacks Project, `C ≅ P¹_K` and `X = P¹_R`). -/
def PointedGenusZeroSemistableModelStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (C : Scheme.{u}) (c : C ⟶ Spec (.of K)),
    IsSmoothProperCurve c → c.genus = 0 → (∃ s : Spec (.of K) ⟶ C, s ≫ c = 𝟙 _) →
      ∃ (X : Scheme.{u}) (x : X ⟶ Spec (.of R)) (i : C ⟶ X),
        IsSemistableCurve x ∧ Langlands.AlgebraicGeometry.HasNormalStalks X ∧
          IsPullback i c x (Spec.algebraMap R K)

end Langlands.AbelianScheme
