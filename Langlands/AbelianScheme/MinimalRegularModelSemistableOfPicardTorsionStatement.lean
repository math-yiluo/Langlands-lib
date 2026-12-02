import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.MinimalRegularModel
import Langlands.AbelianScheme.SemistableCurve
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import WeilConjectures.AlgebraicGeometry.Curve
import WeilConjectures.AlgebraicGeometry.Picard.Group

/-! # Minimal regular models of pointed curves with full `ℓ`-torsion are semistable -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Semistable reduction in positive genus (Stacks Project, Semistable Reduction, Sections 16
and 17, tags 0CEG and 0CEI, with Lemma 14.5, tag 0CDG, after Artin and Winters). Let `R` be a
discrete valuation ring with fraction field `K` and residue field `k`, and let
`c : C ⟶ Spec K` be a smooth proper geometrically connected curve of genus `g > 0` with a
`K`-rational point. Let `ℓ` be a prime with `ℓ > 768 g` which is nonzero in `k`, and assume
that the Picard group of `C` contains a subgroup isomorphic to `(ℤ/ℓℤ)^{2g}`. Then every
minimal regular model `x : X ⟶ Spec R` of `C` is a semistable curve over `R`. -/
def MinimalRegularModelSemistableOfPicardTorsionStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (C : Scheme.{u}) (c : C ⟶ Spec (.of K)) (ℓ : ℕ),
    IsSmoothProperCurve c → 0 < c.genus → ℓ.Prime → ((ℓ : IsLocalRing.ResidueField R) ≠ 0) →
      768 * c.genus < ℓ →
      (∃ s : Spec (.of K) ⟶ C, s ≫ c = 𝟙 _) →
      (∃ φ : Multiplicative (Fin (2 * c.genus) → ZMod ℓ) →* C.Pic, Function.Injective φ) →
        ∀ (X : Scheme.{u}) (x : X ⟶ Spec (.of R)) (i : C ⟶ X),
          IsMinimalRegularModel c x i → IsSemistableCurve x

end Langlands.AbelianScheme
