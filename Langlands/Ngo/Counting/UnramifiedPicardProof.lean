import Langlands.Ngo.Counting.UnramifiedPicard
import Langlands.Ngo.Counting.CompletedPicardProof

/-! # Unramified representatives via periodicity and integral Lang lifting -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel BaseChange.Unitary Function Endoscopy.TwistedConjugacy
open scoped NNReal

universe u

private lemma periodic_lift {R P : Type*} [Group R] [Group P]
    (φ : R →* P) (hφ : Function.Surjective φ) (σ : R ≃* R) (s : P ≃* P)
    (he : Semiconj φ σ s) (hp : ∀ p, ∃ n : ℕ, 0 < n ∧ IsPeriodicPt s n p)
    (hl : ∀ n : ℕ, 0 < n → ∀ k, φ k = 1 → ∃ d, φ d = 1 ∧ k * σ^[n] d = d)
    (p : P) : ∃ (x : R) (n : ℕ), 0 < n ∧ IsPeriodicPt σ n x ∧ φ x = p := by
  obtain ⟨a, rfl⟩ := hφ p
  obtain ⟨n, hn, ha⟩ := hp (φ a)
  obtain ⟨d, hd, h⟩ := hl n hn (a⁻¹ * σ^[n] a) (by
    rw [map_mul, map_inv, he.iterate_right n a, ha.eq, inv_mul_cancel])
  refine ⟨a * d, n, hn, ?_, by rw [map_mul, hd, mul_one]⟩
  have hm (m : ℕ) : σ^[m] (a * d) = σ^[m] a * σ^[m] d := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [iterate_succ_apply', ih, map_mul]
  rw [mul_assoc] at h
  exact (hm n).trans (inv_mul_eq_iff_eq_mul.mp h)

section Comparison

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

local notation "U" => inertiaFixedField F
local notation "L" => CompletedField F
variable (i : (inertiaFixedField F) →ₐ[F] CompletedField F)
variable (hi : ∀ a, i a = ((fixedFieldEquiv F).symm a : CompletedField F))
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (M : IntegralModel ↥𝒪[F] F T.toGrp)

include hi

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000

private theorem completed_integer_intersection (x : U) :
    i x ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ x ∈ Set.range (algebraMap (fixedFieldIntegers F) U) := by
  rw [completed_integer_iff, hi, UniformSpace.Completion.norm_coe]
  change (fixedFieldValuation F x : ℝ) ≤ 1 ↔ _
  rw [← NNReal.coe_one, NNReal.coe_le_coe]
  constructor
  · exact fun hx => ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.property

private theorem unramified_kernel (b : affinePoints T.toGrp (CommAlgCat.of F U)) :
    unramifiedPicardClass M i b = 1 ↔ (baseChangeCoeffEquiv F U T.toGrp).symm b ∈
      M.baseChangeUnramified.integralPoints := by
  let : Algebra ↥𝒪[F] (fixedFieldIntegers F) := Valuation.HasExtension.instAlgebraInteger
    (vR := valuation F) (vA := fixedFieldValuation F)
  let : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) U := Valuation.HasExtension.instIsScalarTowerInteger
    (vR := valuation F) (vA := fixedFieldValuation F)
  let : (valuation F).HasExtension (valuation L) := completedHasExtension F
  let : IsScalarTower ↥𝒪[F] ↥𝒪[L] L := IsScalarTower.of_algebraMap_eq' rfl
  let c := affinePointMap T.toGrp (CommAlgCat.ofHom i) b
  change picardClass M L ((baseChangeCoeffEquiv F L T.toGrp).symm c) = 1 ↔ _
  rw [picardClass_eq_one, ← (M.baseChangeValued L).mem_coefficientIntegralPoints_iff F L c,
    ← M.baseChangeUnramified.mem_coefficientIntegralPoints_iff F U b]
  refine (M.mem_baseChange_coefficientIntegralPoints_iff_genericCoordinates ↥𝒪[L] L c).trans ?_
  refine Iff.trans ?_ (M.mem_baseChange_coefficientIntegralPoints_iff_genericCoordinates
    (fixedFieldIntegers F) U b).symm
  apply forall_congr'
  intro a
  unfold c
  rw [affinePointEvaluation_map T.toGrp (CommAlgCat.ofHom i) b (M.genericCoordinate a)]
  exact completed_integer_intersection F i hi _

private theorem unramified_aut (δ : Gal(U/F))
    (hτ : ∀ z : L, completedFieldAut F δ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
      z ∈ Set.range (algebraMap ↥𝒪[L] L)) (b : affinePoints T.toGrp (CommAlgCat.of F U)) :
    unramifiedPicardClass M i (GaloisPoint.conjugate F U T.toGrp δ b) =
      picardAut M L (completedFieldAut F δ) hτ (unramifiedPicardClass M i b) := by
  let τ := completedFieldAut F δ
  have hc : i.comp δ.toAlgHom = τ.toAlgHom.comp i := by
    ext x
    change i (δ x) = completedFieldAut F δ (i x)
    rw [hi, hi, completedFieldAut_coe]
    rfl
  let e := baseChangeCoeffEquiv F L T.toGrp
  let g := affinePointMap T.toGrp (CommAlgCat.ofHom i)
  change picardClass M L (e.symm _) = picardAut M L τ hτ (picardClass M L (e.symm (g b)))
  rw [picardAut_class]
  apply congrArg (picardClass M L)
  apply e.injective
  rw [e.apply_symm_apply, baseChangeCoeffEquiv_rationalConjugate, MulEquiv.apply_symm_apply]
  exact (Lie.affineMap_comp T.toGrp δ.toAlgHom i b).symm.trans
    (hc ▸ Lie.affineMap_comp T.toGrp i τ.toAlgHom b)

private theorem unramified_surjective [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom]
    [Smooth M.group.X.hom] [ConnectedSpace (integralSpecialFibre F M.group).X.left] :
    Function.Surjective (unramifiedPicardClass M i) := by
  obtain ⟨Fr, hFr⟩ := (completedPoints F).1
  obtain ⟨_, i', hi', hpts⟩ := (completedPoints F).2 Fr hFr
  have hii : i' = i := AlgHom.ext fun a => (hi' a).trans (hi a).symm
  rw [hii] at hpts
  obtain ⟨_, J, _, hJ, _, _, hper, _⟩ := hpts T.toGrp
  let δ := Fr.restrictNormal U
  let τ := completedFieldAut F δ
  let σ := rationalConjugate F L T.toGrp τ
  let s := picardAut M L τ (completedFieldAut_integer F δ)
  let e := baseChangeCoeffEquiv F L T.toGrp
  have hs : Semiconj e σ (MulDistribMulAction.toMulEquiv
      (affinePoints T.toGrp (CommAlgCat.of F L)) τ) :=
    fun a => baseChangeCoeffEquiv_rationalConjugate F L T.toGrp τ a
  intro p
  obtain ⟨x, n, hn, hx, rfl⟩ := periodic_lift (picardClass M L) (picardClass_surjective M L)
    σ s (fun a => (picardAut_class M L τ _ a).symm) (completedPicard_periodic F T M δ)
    (fun n hn k hk => by
      obtain ⟨d, hd, hd'⟩ := (completedLang F Fr hFr).2 M n hn k ((picardClass_eq_one M L k).mp hk)
      exact ⟨d, (picardClass_eq_one M L d).mpr hd, hd'⟩) p
  obtain ⟨a, ha⟩ := (hper (e x)).mp ⟨n, hn, hx.map hs⟩
  obtain ⟨b, _, hb⟩ := hJ a
  refine ⟨b, congrArg (picardClass M L) ?_⟩
  exact e.symm_apply_eq.mpr (hb.trans ha)

end Comparison
set_option maxHeartbeats 1200000 in
/-- The unramified point presentation with integral kernel and Galois action. -/
theorem unramifiedPicard : UnramifiedPicardStatement.{u} := by
  intro F _ _ _ _ U L i hi T _ _ M _ _ f
  exact ⟨unramified_surjective F i hi T M, unramified_kernel F i hi T M,
    fun δ hτ => unramified_aut F i hi T M δ hτ⟩

end Langlands.Ngo.Counting
