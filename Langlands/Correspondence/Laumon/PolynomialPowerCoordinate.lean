import Langlands.Correspondence.Laumon.PolynomialOriginSupport
import Langlands.Correspondence.Laumon.PolynomialRootLocalTerm
import Langlands.Correspondence.Laumon.SupportedClassPullbackNormalization

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Polynomial
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "A" => affineSchemeOver k k[X]
local notation "Z" f => affineSchemeOver k (AdjoinRoot f)
local notation "L" => boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
local notation "H" => boundedConstructibleTateTwist ℓ (point k) 1 2
local notation "o" => polynomialPoint (0 : k)

variable {U B : Over (Spec (.of k))}
  [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
  [QuasiCompact B.hom] [IsProper B.hom]

/-- The degree-one term for a coordinate whose zero fibre is a rational point. -/
def polynomialReducedPointFactor {t : U ⟶ A} {x : RationalPoint U}
    (sx : IsPullback (𝟙 (point k)) x o t)
    (ψ : (L (toPoint U)).obj H ⟶ dualizingComplex' ℓ U) :
    End (𝟙_ (Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)) :=
  (borelMooreOfSupportedTranspose ℓ x
    (supportedClassPullback ℓ sx (polynomialOriginTransposedClass ℓ) ≫
      dualizingPullbackComparison ℓ t (dualizingCurveToConstant ℓ A).symm ψ)).integral

/-- Pulling the class of the origin back by a power of an affine coordinate gives
the corresponding multiple of the degree-one term. -/
theorem integral_supportedPolynomialPower_eq_nsmul [Infinite k] {m : ℕ} (hm : 0 < m)
    {t : U ⟶ A} {i : B ⟶ U} {v : B ⟶ Z ((X : k[X]) ^ m)}
    (sq : IsPullback v i (polynomialZeroInclusionOver ((X : k[X]) ^ m)) t)
    (b : RationalPoint B) (sb : IsPullback (𝟙 (point k)) b (polynomialOriginReduction hm) v)
    (x : RationalPoint U) (hx : b ≫ i = x) (sx : IsPullback (𝟙 (point k)) x o t)
    (ψ : (L (toPoint U)).obj H ⟶ dualizingComplex' ℓ U) :
    (supportedBorelMooreSection ℓ
      (sq.paste_horiz (isPullback_polynomialZeroInclusionOver ((X : k[X]) ^ m)).flip)
      (polynomialOriginClass ℓ) (dualizingCurveToConstant ℓ A).hom ψ).integral =
        m • polynomialReducedPointFactor ℓ sx ψ := by
  have hClass := supportedBorelMooreSection_pullback ℓ
    (isPullback_polynomialZeroInclusionOver ((X : k[X]) ^ m)).flip sq
    (polynomialOriginClass ℓ) (dualizingCurveToConstant ℓ A).hom
    (dualizingCurveToConstant ℓ A).symm ψ
  rw [← hClass]
  exact integral_polynomialPower_pullback_eq_nsmul ℓ hm sq b sb x hx sx _
    (polynomialZeroIntegral_pow_eq_nsmul ℓ m)

/-- On a nonempty one-point étale branch over the thick origin, the multiple is the
length of the stalk. The reduced branch gives the zero fibre of the coordinate. -/
theorem integral_supportedPolynomialPower_eq_length [IsAlgClosed k]
    [Subsingleton B.left] {m : ℕ} (hm : 0 < m)
    {t : U ⟶ A} {i : B ⟶ U} {v : B ⟶ Z ((X : k[X]) ^ m)} [Etale v.left]
    (sq : IsPullback v i (polynomialZeroInclusionOver ((X : k[X]) ^ m)) t)
    (b : B.left) (ψ : (L (toPoint U)).obj H ⟶ dualizingComplex' ℓ U) :
    ∃ (x : RationalPoint U) (sx : IsPullback (𝟙 (point k)) x o t),
      (supportedBorelMooreSection ℓ
        (sq.paste_horiz (isPullback_polynomialZeroInclusionOver ((X : k[X]) ^ m)).flip)
        (polynomialOriginClass ℓ) (dualizingCurveToConstant ℓ A).hom ψ).integral =
        (Module.length (B.left.presheaf.stalk b) (B.left.presheaf.stalk b)).toNat •
          polynomialReducedPointFactor ℓ sx ψ := by
  obtain ⟨r, sr⟩ := exists_isPullback_polynomialOriginReduction_of_etale hm v b
  have sx : IsPullback (𝟙 (point k)) (r ≫ i) o t := by
    simpa only [polynomialOriginReduction_comp_inclusion] using sr.paste_vert sq
  refine ⟨r ≫ i, sx, ?_⟩
  rw [length_etale_thickOrigin_stalk hm v.left b, ENat.toNat_natCast]
  exact integral_supportedPolynomialPower_eq_nsmul ℓ hm sq r sr (r ≫ i) rfl sx ψ

end Langlands.Henniart.Laumon
