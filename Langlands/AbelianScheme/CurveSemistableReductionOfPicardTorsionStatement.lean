import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.SemistableCurve
import Langlands.AlgebraicGeometry.Picard.ValuationBaseNormality
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import WeilConjectures.AlgebraicGeometry.Curve
import WeilConjectures.AlgebraicGeometry.Picard.Group

/-! # Semistable reduction of a curve with a rational point and full `ℓ`-torsion -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The core case of the semistable reduction theorem for curves (Stacks Project, Semistable
Reduction, Sections 15–17, tags 0CDK, 0CEG and 0CEI, after Artin and Winters). Let `R` be a
discrete valuation ring with fraction field `K` and residue field `k`, and let `C` be a smooth
proper geometrically connected curve of genus `g` over `K`. Let `ℓ` be a prime with
`ℓ > 768 g` which is nonzero in `k`. Assume that `C` has a `K`-rational point and that the
Picard group of `C` contains a subgroup isomorphic to `(ℤ/ℓℤ)^{2g}` (an injective group
homomorphism `(ℤ/ℓℤ)^{2g} → Pic(C)`). Then `C` is the generic fibre of a normal semistable
curve `X` over `R`: the square formed by `i : C ⟶ X`, `c : C ⟶ Spec K`, `x : X ⟶ Spec R` and
`Spec K ⟶ Spec R` is a pullback. The genus is `AlgebraicGeometry.Scheme.Hom.genus`, the
dimension of the space of global differential forms. -/
def CurveSemistableReductionOfPicardTorsionStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (C : Scheme.{u}) (c : C ⟶ Spec (.of K)) (ℓ : ℕ),
    IsSmoothProperCurve c → ℓ.Prime → ((ℓ : IsLocalRing.ResidueField R) ≠ 0) →
      768 * c.genus < ℓ →
      (∃ s : Spec (.of K) ⟶ C, s ≫ c = 𝟙 _) →
      (∃ φ : Multiplicative (Fin (2 * c.genus) → ZMod ℓ) →* C.Pic, Function.Injective φ) →
        ∃ (X : Scheme.{u}) (x : X ⟶ Spec (.of R)) (i : C ⟶ X),
          IsSemistableCurve x ∧ Langlands.AlgebraicGeometry.HasNormalStalks X ∧
            IsPullback i c x (Spec.algebraMap R K)

end Langlands.AbelianScheme
