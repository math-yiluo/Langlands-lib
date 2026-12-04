import Langlands.Correspondence.Laumon.PolynomialSupportSection
import Langlands.Correspondence.Laumon.SupportedClassProperPushforward

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Polynomial
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k]

local notation "A" => affineSchemeOver k k[X]
local notation "Z" f => affineSchemeOver k (AdjoinRoot f)

variable (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D" V => Dᵇc(Over.left V)⟦Λ⟧
local notation "P" => boundedConstructibleLowerShriek ℓ
local notation "L" => boundedConstructibleUpperStar Λ ℓ

/-- The transposed supported class on the polynomial zero scheme. -/
def polynomialZeroTransposedClass (f : k[X]) :
    (P (polynomialZeroInclusionOver f)).obj (𝟙_ (D (Z f))) ⟶ dualizingComplex' ℓ A :=
  supportedDualizingTranspose ℓ (polynomialZeroInclusionOver f) (polynomialZeroSection ℓ f)

theorem borelMooreOfSupportedTranspose_polynomialZero (f : k[X]) :
    borelMooreOfSupportedTranspose ℓ (polynomialZeroInclusionOver f)
      (polynomialZeroTransposedClass ℓ f) = polynomialZeroSection ℓ f :=
  borelMooreOfSupportedTranspose_supportedDualizingTranspose ℓ _ _

private theorem isIso_polynomialOriginPushforward (m : ℕ) (hm : 0 < m) :
    IsIso (properSupportComparison ℓ (polynomialOriginReduction (k := k) hm)
      (polynomialZeroInclusionOver (k := k) ((X : k[X]) ^ m))) := by
  have := isUniversalHomeomorphism_left_of_range_eq_univ (polynomialOriginReduction (k := k) hm)
    (polynomialOriginReduction_covers hm)
  exact isIso_properSupportComparison ℓ _ _

local notation "Q" => 𝟙_ (D (point k))
local notation "o" => polynomialPoint (0 : k)
local notation "H" => boundedConstructibleTateTwist ℓ (point k) 1 2

/-- The class on the reduced point obtained from the monic degree-one model. -/
def polynomialOriginTransposedClass : (P o).obj Q ⟶ dualizingComplex' ℓ A :=
  let b := polynomialOriginReduction (k := k) Nat.zero_lt_one
  let i := polynomialZeroInclusionOver (k := k) ((X : k[X]) ^ (1 : ℕ))
  haveI := isIso_polynomialOriginPushforward ℓ 1 Nat.zero_lt_one (k := k)
  eqToHom (congrArg (fun f : RationalPoint A ↦ (P f).obj Q)
    (polynomialOriginReduction_comp_inclusion (k := k) Nat.zero_lt_one).symm) ≫
      inv (properSupportComparison ℓ b i) ≫ polynomialZeroTransposedClass ℓ (X ^ (1 : ℕ))

private theorem borelMooreOfSupportedTranspose_cast
    {V : Over (Spec (.of k))} [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    [IsSeparated V.hom] {f g : RationalPoint V} (h : f = g)
    (ξ : (P g).obj Q ⟶ dualizingComplex' ℓ V) :
    borelMooreOfSupportedTranspose ℓ f
      (eqToHom (congrArg (fun t : RationalPoint V ↦ (P t).obj Q) h) ≫ ξ) =
        borelMooreOfSupportedTranspose ℓ g ξ := by
  subst g
  simp only [eqToHom_refl, Category.id_comp]

private theorem polynomialZeroSection_integral_congr {f g : k[X]} (h : f = g)
    [IsProper (Z f).hom] [IsProper (Z g).hom] :
    (polynomialZeroSection ℓ f).integral = (polynomialZeroSection ℓ g).integral := by
  subst h
  rfl

/-- The transposed class from the reduced point has the monic degree-one integral. -/
theorem integral_polynomialOriginTransposedClass :
    (borelMooreOfSupportedTranspose ℓ o (polynomialOriginTransposedClass (k := k) ℓ)).integral =
      polynomialZeroIntegral ℓ (X : k[X]) monic_X := by
  let b := polynomialOriginReduction (k := k) Nat.zero_lt_one
  let i := polynomialZeroInclusionOver (k := k) ((X : k[X]) ^ (1 : ℕ))
  have : IsProper (Z ((X : k[X]) ^ (1 : ℕ))).hom := isProper_polynomialZeroOver_of_monic (monic_X.pow 1)
  have := isIso_polynomialOriginPushforward ℓ 1 Nat.zero_lt_one (k := k)
  have h := borelMooreOfSupportedTranspose_cast ℓ
    (polynomialOriginReduction_comp_inclusion (k := k) Nat.zero_lt_one).symm
    (inv (properSupportComparison ℓ b i) ≫
      polynomialZeroTransposedClass ℓ (X ^ (1 : ℕ)))
  change borelMooreOfSupportedTranspose ℓ o (polynomialOriginTransposedClass ℓ) = _ at h
  rw [h, ← BorelMooreSection.integral_pushforward b,
    ← borelMooreOfSupportedTranspose_pushforward ℓ b i, IsIso.hom_inv_id_assoc,
    borelMooreOfSupportedTranspose_polynomialZero]
  have : IsProper (Z (X : k[X])).hom := isProper_polynomialZeroOver_of_monic monic_X
  exact polynomialZeroSection_integral_congr ℓ (pow_one (X : k[X]))

/-- The origin class viewed on the rational reduction of a positive thickening. -/
def polynomialOriginClassOnReduction {m : ℕ} (hm : 0 < m) :
    (P (polynomialOriginReduction hm ≫ polynomialZeroInclusionOver (k := k) ((X : k[X]) ^ m))).obj Q ⟶
      dualizingComplex' ℓ A :=
  eqToHom (congrArg (fun a : RationalPoint A ↦ (P a).obj Q)
    (polynomialOriginReduction_comp_inclusion hm)) ≫ polynomialOriginTransposedClass ℓ

private theorem integral_polynomialZeroTransposedClass_eq_nsmul {m : ℕ} (hm : 0 < m)
    [IsProper (Z ((X : k[X]) ^ m)).hom]
    (hPower : polynomialZeroIntegral ℓ ((X : k[X]) ^ m) (monic_X.pow m) =
      m • polynomialZeroIntegral ℓ (X : k[X]) monic_X) :
    (borelMooreOfSupportedTranspose ℓ (polynomialZeroInclusionOver (k := k) ((X : k[X]) ^ m))
      (polynomialZeroTransposedClass ℓ (X ^ m))).integral =
      m • (borelMooreOfSupportedTranspose ℓ
        (polynomialOriginReduction hm ≫ polynomialZeroInclusionOver (k := k) ((X : k[X]) ^ m))
        (polynomialOriginClassOnReduction (k := k) ℓ hm)).integral := by
  rw [polynomialOriginClassOnReduction,
    borelMooreOfSupportedTranspose_cast ℓ (polynomialOriginReduction_comp_inclusion hm),
    integral_polynomialOriginTransposedClass, borelMooreOfSupportedTranspose_polynomialZero]
  exact hPower

/-- The power integral equality identifies the thick-origin class with the multiple
of the class pushed forward from its reduction. -/
theorem polynomialZeroTransposedClass_pow_eq_nsmul {m : ℕ} (hm : 0 < m)
    (hPower : polynomialZeroIntegral ℓ ((X : k[X]) ^ m) (monic_X.pow m) =
      m • polynomialZeroIntegral ℓ (X : k[X]) monic_X) :
    polynomialZeroTransposedClass ℓ ((X : k[X]) ^ m) =
      properSupportComparison ℓ (polynomialOriginReduction hm)
        (polynomialZeroInclusionOver (k := k) ((X : k[X]) ^ m)) ≫
          (m • polynomialOriginClassOnReduction (k := k) ℓ hm) := by
  have : IsProper (Z ((X : k[X]) ^ m)).hom := isProper_polynomialZeroOver_of_monic (monic_X.pow m)
  exact supportedTranspose_eq_nsmul_pushforward ℓ _ _ (polynomialOriginReduction_covers hm)
    _ _ m (integral_polynomialZeroTransposedClass_eq_nsmul ℓ hm hPower)

/-- The transposed polynomial-zero class is the supported pullback followed by
the chosen dualizing comparison on the affine line. -/
theorem polynomialZeroTransposedClass_eq (f : k[X]) :
    polynomialZeroTransposedClass ℓ f =
      supportedClassPullbackFromPoint ℓ H (isPullback_polynomialZeroInclusionOver f).flip
        (supportedTranspose ℓ o (polynomialOriginClass ℓ) ≫ (dualizingCurveToConstant ℓ A).hom) ≫
          (dualizingCurveToConstant ℓ A).inv := by
  unfold polynomialZeroTransposedClass polynomialZeroSection supportedBorelMooreSection
  exact supportedDualizingTranspose_borelMooreOfSupportedTranspose ℓ _ _

/-- The multiple on the thick origin can be read with coefficients pulled back
from the ground point, before any comparison on the target of an ambient pullback. -/
theorem polynomialZeroSupportedClass_pow_eq_nsmul {m : ℕ} (hm : 0 < m)
    (hPower : polynomialZeroIntegral ℓ ((X : k[X]) ^ m) (monic_X.pow m) =
      m • polynomialZeroIntegral ℓ (X : k[X]) monic_X) :
    supportedClassPullbackFromPoint ℓ H
      (isPullback_polynomialZeroInclusionOver (k := k) ((X : k[X]) ^ m)).flip
      (supportedTranspose ℓ o (polynomialOriginClass ℓ) ≫ (dualizingCurveToConstant ℓ A).hom) =
      properSupportComparison ℓ (polynomialOriginReduction hm)
        (polynomialZeroInclusionOver (k := k) ((X : k[X]) ^ m)) ≫
          (m • (polynomialOriginClassOnReduction (k := k) ℓ hm ≫ (dualizingCurveToConstant ℓ A).hom)) := by
  rw [← cancel_mono (dualizingCurveToConstant ℓ A).inv]
  simp only [Category.assoc, Preadditive.nsmul_comp, Iso.hom_inv_id, Category.comp_id]
  exact (polynomialZeroTransposedClass_eq ℓ _).symm.trans
    (polynomialZeroTransposedClass_pow_eq_nsmul ℓ hm hPower)

section Transfer

variable {U B : Over (Spec (.of k))}
  [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
  [QuasiCompact B.hom] [IsProper B.hom]

private theorem supportedClassPullback_cast {t : U ⟶ A}
    {x₀ x₁ : RationalPoint A} {y₀ y₁ : RationalPoint U}
    (hx : x₀ = x₁) (hy : y₀ = y₁)
    (sq₀ : IsPullback (𝟙 (point k)) y₀ x₀ t)
    (sq₁ : IsPullback (𝟙 (point k)) y₁ x₁ t)
    (ξ : (P x₁).obj Q ⟶ dualizingComplex' ℓ A) :
    supportedClassPullback ℓ sq₀
        (eqToHom (congrArg (fun a : RationalPoint A ↦ (P a).obj Q) hx) ≫ ξ) =
      eqToHom (congrArg (fun a : RationalPoint U ↦ (P a).obj Q) hy) ≫
        supportedClassPullback ℓ sq₁ ξ := by
  subst x₁ y₁
  simp only [eqToHom_refl, Category.id_comp]

/-- A power integral formula transfers through the cartesian square of an affine
coordinate and its thick-origin support. The resulting factor is computed on the
rational point square with the specified coefficient comparison. -/
theorem integral_polynomialPower_pullback_eq_nsmul {m : ℕ} (hm : 0 < m)
    {t : U ⟶ A} {i : B ⟶ U} {v : B ⟶ Z ((X : k[X]) ^ m)}
    (sq : IsPullback v i (polynomialZeroInclusionOver (k := k) ((X : k[X]) ^ m)) t)
    (b : RationalPoint B)
    (sb : IsPullback (𝟙 (point k)) b (polynomialOriginReduction hm) v)
    (x : RationalPoint U) (hx : b ≫ i = x) (sx : IsPullback (𝟙 (point k)) x o t)
    (ν : (L t).obj (dualizingComplex' ℓ A) ⟶ dualizingComplex' ℓ U)
    (hPower : polynomialZeroIntegral ℓ ((X : k[X]) ^ m) (monic_X.pow m) =
      m • polynomialZeroIntegral ℓ (X : k[X]) monic_X) :
    (borelMooreOfSupportedTranspose ℓ i
      (supportedClassPullback ℓ sq (polynomialZeroTransposedClass ℓ (X ^ m)) ≫ ν)).integral =
      m • (borelMooreOfSupportedTranspose ℓ x
        (supportedClassPullback ℓ sx (polynomialOriginTransposedClass ℓ) ≫ ν)).integral := by
  have : IsProper (Z ((X : k[X]) ^ m)).hom := isProper_polynomialZeroOver_of_monic (monic_X.pow m)
  let r := polynomialOriginReduction (k := k) hm
  let j := polynomialZeroInclusionOver (k := k) ((X : k[X]) ^ m)
  let h0 : r ≫ j = o := polynomialOriginReduction_comp_inclusion (k := k) hm
  let ζ := polynomialOriginClassOnReduction (k := k) ℓ hm
  have h := integral_polynomialZeroTransposedClass_eq_nsmul ℓ hm hPower
  rw [integral_supportedPullback_eq_nsmul_of_reduction ℓ sq r
    (polynomialOriginReduction_covers hm) b sb _ ζ ν m h]
  simp only [ζ, polynomialOriginClassOnReduction,
    reassoc_of% (supportedClassPullback_cast ℓ h0 hx (sb.paste_vert sq) sx)]
  rw [borelMooreOfSupportedTranspose_cast ℓ hx]

end Transfer

end Langlands.Henniart.Laumon
