import Langlands.Correspondence.Laumon.PolynomialLineComparison
import Langlands.Correspondence.Laumon.PolynomialOriginSupport
import Langlands.Correspondence.Laumon.PolynomialRootLocalTerm
import Langlands.Correspondence.Laumon.SupportedClassChartComparison
import WeilConjectures.SmoothPurity.UpperShriekSmoothBaseChange

/-!
# Supported multiplicity of a power of an affine coordinate

The polynomial power integral identifies the supported transpose on the
thickened origin with the multiple of the class from the reduced origin.
Normalizing the coefficients on the field transports this equality to a
cartesian zero fibre and to its reduced point.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Polynomial
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D[" W "]" => Dᵇc(Over.left W)⟦Λ⟧
local notation "L[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "R[" f "]" => boundedConstructibleLowerShriek ℓ f
local notation "E[" f "]" => boundedConstructibleUpperShriek ℓ f
local notation "J[" f "]" => boundedConstructibleUpperShriekAdjunction ℓ f
local notation "unit(" W ")" => (𝟙_ D[W])
local notation "A" => relativeAffineLine (point k)
local notation "P" => affineSchemeOver k (Polynomial k)
local notation "Z" m => affineSchemeOver k (AdjoinRoot ((X : k[X]) ^ m))
local notation "o" => relativeLineZero (point k)
local notation "oP" => polynomialPoint (0 : k)
local notation "lineIso" => polynomialLineOverIso k
local notation "T" => boundedConstructibleTateTwist ℓ (point k) 1 2
local notation "φ" => dualizingCurveToConstant ℓ P
local notation "c" => AffineSpace.lineCoord (Spec (CommRingCat.of k))

omit [Fact (ringChar k).Prime] in
private lemma isPullback_polynomialLineComparison_inv :
    IsPullback (𝟙 (point k)) o oP (inv (lineIso).hom) := by
  refine IsPullback.of_horiz_isIso ⟨?_⟩
  rw [Category.id_comp, ← polynomialPoint_zero_comp_lineComparison, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

private lemma supportedClassPullbackFromPoint_lineComparison_inv
    (z : R[oP].obj unit(point k) ⟶ L[toPoint P].obj T) :
    supportedClassPullbackFromPoint ℓ T isPullback_polynomialLineComparison
        (supportedClassPullbackFromPoint ℓ T isPullback_polynomialLineComparison_inv z) = z := by
  rw [supportedClassPullbackFromPoint_paste]
  exact (supportedClassPullbackFromPoint_congr ℓ T _ (IsPullback.of_id_fst (f := oP))
    (Category.id_comp _) (IsIso.hom_inv_id (lineIso).hom) z).trans
      (supportedClassPullbackFromPoint_id ℓ T IsPullback.of_id_fst z)

/-- The polynomial model's origin class in affine-space coordinates. -/
def affineLineOriginSupportedClass : R[o].obj unit(point k) ⟶ L[toPoint A].obj T :=
  supportedClassPullbackFromPoint ℓ T isPullback_polynomialLineComparison_inv
    (supportedTranspose ℓ oP (polynomialOriginClass ℓ) ≫ (φ).hom)

set_option backward.isDefEq.respectTransparency false in
/-- The normalized origin class has invertible exceptional adjoint. -/
theorem isIso_affineLineOriginSupportedClass_adjoint :
    IsIso ((J[o].homEquiv unit(point k) (L[toPoint A].obj T))
      (affineLineOriginSupportedClass (k := k) ℓ)) := by
  have sq := isPullback_polynomialLineComparison_inv (k := k)
  have : IsOpenImmersion (inv (lineIso).hom).left := inferInstanceAs
    (IsOpenImmersion ((Over.forget (Spec (.of k))).map (inv (lineIso).hom)))
  have := isIso_upperShriekBaseChange_of_isOpenImmersion_right ℓ sq (L[toPoint P].obj T)
  have : IsIso (polynomialOriginClass (k := k) ℓ) := by
    unfold polynomialOriginClass sectionClass
    infer_instance
  have : IsIso ((J[oP].homEquiv unit(point k) (L[toPoint P].obj T))
      (supportedTranspose ℓ oP (polynomialOriginClass ℓ) ≫ (φ).hom)) := by
    rw [Adjunction.homEquiv_naturality_right, supportedTranspose, Equiv.apply_symm_apply]
    infer_instance
  exact isIso_homEquiv_supportedClassPullbackFromPoint ℓ sq T _

/-- The reduced degree-one comparison class of the polynomial model in affine-space coordinates. -/
def affineLineReducedSupportedClass : R[o].obj unit(point k) ⟶ L[toPoint A].obj T :=
  supportedClassPullbackFromPoint ℓ T isPullback_polynomialLineComparison_inv
    (polynomialOriginTransposedClass ℓ ≫ (φ).hom)

variable {U B : Over (Spec (.of k))}
  [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
  [LocallyOfFiniteType B.hom] [QuasiCompact B.hom] [IsSeparated B.hom]
  {i : B ⟶ U}

private theorem supportedClassPullbackFromPoint_cast_origin {a b : RationalPoint P}
    {t' : U ⟶ P} {x : RationalPoint U} (h : a = b)
    (sa : IsPullback (𝟙 (point k)) x a t') (sb : IsPullback (𝟙 (point k)) x b t')
    (z : R[b].obj unit(point k) ⟶ L[toPoint P].obj T) :
    supportedClassPullbackFromPoint ℓ T sa
        (eqToHom (congrArg (fun x : RationalPoint P ↦ R[x].obj unit(point k)) h) ≫ z) =
      supportedClassPullbackFromPoint ℓ T sb z := by
  subst b
  simp only [eqToHom_refl, Category.id_comp]

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback along a power of an affine coordinate gives the multiple of the reduced
class as an equality of supported morphisms, with the coefficient from the field. -/
theorem supportedClassPullbackFromPoint_affineLine_power [Infinite k] {t : U ⟶ A} {m : ℕ}
    (hm : 0 < m)
    (r : RationalPoint B)
    (sPow : IsPullback (toPoint B) i o (affineLineFunction U ((t.left.appTop c) ^ m)))
    (sx : IsPullback (𝟙 (point k)) (r ≫ i) o t) {q : B ⟶ Z m}
    (sq : IsPullback q i (polynomialZeroInclusionOver ((X : k[X]) ^ m))
      (coordinateToPolynomialLine t)) :
    supportedClassPullbackFromPoint ℓ T sPow (affineLineOriginSupportedClass ℓ) =
      properSupportComparison ℓ r i ≫
        (m • supportedClassPullbackFromPoint ℓ T sx (affineLineReducedSupportedClass ℓ)) := by
  have : IsClosedImmersion r.left := isClosedImmersion_of_comp_eq_id B.hom r.left (Over.w r)
  have : IsProper r.left := inferInstance
  have sb := isPullback_polynomialOriginReduction hm r sq sx
  have sx' := isPullback_coordinateToPolynomialLine t (r ≫ i) sx
  have sp := (isPullback_polynomialZeroInclusionOver (k := k) ((X : k[X]) ^ m)).flip
  have sj := isPullback_polynomialLineComparison (k := k)
  have he : supportedClassPullbackFromPoint ℓ T sj (affineLineOriginSupportedClass ℓ) =
      supportedTranspose ℓ oP (polynomialOriginClass ℓ) ≫ (φ).hom :=
    supportedClassPullbackFromPoint_lineComparison_inv ℓ _
  have hw : supportedClassPullbackFromPoint ℓ T sj (affineLineReducedSupportedClass ℓ) =
      polynomialOriginTransposedClass ℓ ≫ (φ).hom :=
    supportedClassPullbackFromPoint_lineComparison_inv ℓ _
  have hPower : supportedClassPullbackFromPoint ℓ T sPow (affineLineOriginSupportedClass ℓ) =
      supportedClassPullbackFromPoint ℓ T sq (supportedClassPullbackFromPoint ℓ T sp
        (supportedTranspose ℓ oP (polynomialOriginClass ℓ) ≫ (φ).hom)) := by
    rw [← he, supportedClassPullbackFromPoint_paste, supportedClassPullbackFromPoint_paste]
    exact supportedClassPullbackFromPoint_congr ℓ T _ _ (by simp only [comp_toPoint,
      Category.comp_id]) (by rw [Category.assoc, coordinateToPolynomialLine_power]) _
  have hRed : supportedClassPullbackFromPoint ℓ T sx (affineLineReducedSupportedClass ℓ) =
      supportedClassPullbackFromPoint ℓ T sx' (polynomialOriginTransposedClass ℓ ≫ (φ).hom) := by
    rw [← hw, supportedClassPullbackFromPoint_paste]
    exact supportedClassPullbackFromPoint_congr ℓ T _ _ (Category.id_comp _).symm
      (coordinateToPolynomialLine_comp t).symm _
  have hPC (y : R[polynomialOriginReduction hm ≫ polynomialZeroInclusionOver ((X : k[X]) ^ m)].obj
      unit(point k) ⟶ L[toPoint P].obj T) :
      supportedClassPullbackFromPoint ℓ T sq (properSupportComparison ℓ (polynomialOriginReduction hm)
        (polynomialZeroInclusionOver ((X : k[X]) ^ m)) ≫ y) =
      properSupportComparison ℓ r i ≫ supportedClassPullbackFromPoint ℓ T (sb.paste_vert sq) y := by
    simp only [supportedClassPullbackFromPoint_apply, ← Category.assoc,
      supportedClassPullback_properSupportComparison ℓ sb sq]
  rw [hPower, polynomialZeroSupportedClass_pow_eq_nsmul ℓ hm
    (polynomialZeroIntegral_pow_eq_nsmul ℓ m), hRed, hPC, map_nsmul]
  simp only [polynomialOriginClassOnReduction, Category.assoc]
  rw [supportedClassPullbackFromPoint_cast_origin ℓ
    (polynomialOriginReduction_comp_inclusion hm) (sb.paste_vert sq) sx' _]

end Langlands.Henniart.Laumon
