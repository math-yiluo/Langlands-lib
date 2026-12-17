import Langlands.GroupScheme.IntegralModel.ValuedIntegralPointDescent
import Langlands.GroupScheme.IntegralModel.IntegralPointAutomorphisms
import Langlands.GroupScheme.IntegralModel.LocalIntegralSeparation
import Langlands.GroupScheme.IntegralModel.LocalCompactPoints

/-! # Local Picard points from an integral model -/

noncomputable section
namespace Langlands.Ngo.Counting

open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

universe u

variable {F : Type u} [Field F] [ValuativeRel F]
  {J : CommGroupScheme (Spec (CommRingCat.of F))}
  (M : IntegralModel ↥𝒪[F] F J.toGrp)
  (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L]

local notation "T" => rationalPoints (baseChanged F L J.toGrp)
local notation "N" => IntegralModel.integralPoints (M.baseChangeValued L)

/-- Points of the local Picard quotient for a valued field extension. -/
abbrev PicardPoints := T ⧸ N

/-- The map from points of the generic fibre to the local quotient. -/
def picardClass : T →* PicardPoints M L := QuotientGroup.mk' N

theorem picardClass_surjective : Function.Surjective (picardClass M L) :=
  QuotientGroup.mk'_surjective _

theorem picardClass_eq_one (a : T) : picardClass M L a = 1 ↔ a ∈ N :=
  QuotientGroup.eq_one_iff _

/-- The kernel on rational points is the image of the original integral model. -/
theorem picardClass_extend_eq_one (a : rationalPoints J.toGrp) :
    picardClass M L (rationalExtend F L J.toGrp a) = 1 ↔ a ∈ M.integralPoints :=
  (picardClass_eq_one M L _).trans (M.mem_integralPoints_rationalExtend_iff_valued L a)

variable (σ : L ≃ₐ[F] L)
  (hσ : ∀ z : L, σ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))

local notation "ρ" => rationalConjugate F L J.toGrp σ

include hσ in
theorem picardIntegral_map : Subgroup.map (ρ).toMonoidHom N = N := by
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation L) := by
    constructor
    intro x y
    change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
      ValuativeRel.valuation L (algebraMap F L x) ≤ ValuativeRel.valuation L (algebraMap F L y)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]
  have h (a : T) : ρ a ∈ N ↔ a ∈ N :=
    M.mem_baseChange_integralPoints_rationalConjugate_iff ↥𝒪[L] L σ hσ a
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (h b).mpr hb
  · intro ha
    obtain ⟨b, rfl⟩ := (ρ).surjective a
    exact ⟨b, (h b).mp ha, rfl⟩

/-- The automorphism on the Picard quotient induced by a coefficient automorphism
preserving and reflecting integrality. -/
def picardAut : PicardPoints M L ≃* PicardPoints M L :=
  QuotientGroup.congr N N ρ (picardIntegral_map M L σ hσ)

theorem picardAut_class (a : T) :
    picardAut M L σ hσ (picardClass M L a) = picardClass M L (ρ a) := rfl

theorem picardAut_extend (a : rationalPoints J.toGrp) :
    picardAut M L σ hσ (picardClass M L (rationalExtend F L J.toGrp a)) =
      picardClass M L (rationalExtend F L J.toGrp a) := by
  rw [picardAut_class]
  apply congrArg (picardClass M L)
  apply (baseChangeCoeffEquiv F L J.toGrp).injective
  simp only [baseChangeCoeffEquiv_rationalConjugate, baseChangeCoeffEquiv_rationalExtend,
    GaloisPoint.conjugate_extend]

/-- Descent under a single coefficient automorphism. This also applies when the field
extension is not algebraic, provided that its fixed elements come from the base. -/
theorem exists_rationalExtend_of_fixedAut {K E : Type u} [Field K] [Field E] [Algebra K E]
    (τ : E ≃ₐ[K] E) (hτ : ∀ z, τ z = z → z ∈ Set.range (algebraMap K E))
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
    (a : rationalPoints (baseChanged K E G)) (ha : rationalConjugate K E G τ a = a) :
    ∃ b, rationalExtend K E G b = a := by
  let x := baseChangeCoeffEquiv K E G a
  have hx : GaloisPoint.conjugate K E G τ x = x := by
    unfold x
    rw [← baseChangeCoeffEquiv_rationalConjugate, ha]
  let f := GaloisPoint.coordinates K G E x
  let i := Algebra.ofId K E
  have hf (r) : f r ∈ i.range := by
    apply hτ
    unfold f
    rw [← GaloisPoint.coordinates_conjugate, hx]
  let e := AlgEquiv.ofInjective i (algebraMap K E).injective
  let b := e.symm.toAlgHom.comp (f.codRestrict i.range hf)
  refine ⟨(rationalCoeffEquiv K G).symm ((GaloisPoint.coordinates K G K).symm b), ?_⟩
  apply (baseChangeCoeffEquiv K E G).injective
  rw [baseChangeCoeffEquiv_rationalExtend, MulEquiv.apply_symm_apply]
  apply (GaloisPoint.coordinates K G E).injective
  ext r
  rw [GaloisPoint.coordinates_extend, Equiv.apply_symm_apply]
  exact congrArg Subtype.val (e.apply_symm_apply (f.codRestrict i.range hf r))

/-- Descent of the fixed classes from the Lang equation on the extended integral points. -/
theorem picardAut_fixed_iff [IsAffine J.X.left]
    (hfixed : ∀ z, σ z = z → z ∈ Set.range (algebraMap F L))
    (hlang : ∀ k ∈ N, ∃ d ∈ N, k * ρ d = d) (p : PicardPoints M L) :
    picardAut M L σ hσ p = p ↔
      ∃ b, picardClass M L (rationalExtend F L J.toGrp b) = p := by
  constructor
  · obtain ⟨a, rfl⟩ := picardClass_surjective M L p
    rw [picardAut_class]
    intro ha
    have hk : a⁻¹ * ρ a ∈ N := QuotientGroup.eq.mp ha.symm
    obtain ⟨d, hd, he⟩ := hlang _ hk
    have h : ρ (a * d) = a * d := by
      rw [mul_assoc] at he
      rw [map_mul]
      exact (eq_inv_mul_iff_mul_eq.mp he.symm).symm
    obtain ⟨b, hb⟩ := exists_rationalExtend_of_fixedAut σ hfixed J.toGrp _ h
    exact ⟨b, by rw [hb, map_mul, (picardClass_eq_one M L d).mpr hd, mul_one]⟩
  · rintro ⟨b, rfl⟩
    exact picardAut_extend M L σ hσ b

section LocalField

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffine J.X.left]

local instance : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology F J.X

/-- The subgroup used for centralizer volumes. -/
def integralOpen : OpenSubgroup (rationalPoints J.toGrp) :=
  ⟨M.integralPoints, M.isOpen_integralPoints_localField⟩

theorem integralOpen_compact : IsCompact (integralOpen M : Set (rationalPoints J.toGrp)) :=
  M.isCompact_integralPoints_localField

end LocalField

end Langlands.Ngo.Counting
