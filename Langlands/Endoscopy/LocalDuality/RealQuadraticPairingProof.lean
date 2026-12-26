import Langlands.Endoscopy.LocalDuality.RealBoundary
import Langlands.Endoscopy.Rigid.Cohomology
import Langlands.Endoscopy.Real.AngularPrincipalSeries

/-! # The real norm-one pairing by cocharacters and conjugation cocycles

`realQuadraticPairing` proves `RealQuadraticPairingStatement`. Over `ℝ` the norm
character is the sign of the scalar, transported along the norm boundary isomorphism
`normBoundary`. The cocharacter formula is `hasRealNormValue_iff_sign`. For the cocycle
formula, the cocycle identity at conjugation makes the `τ`-coordinate of any cocycle at
conjugation real, and `real_boundary_of_coordinate` identifies its class as the boundary
of that real number. -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TwistedConjugacy
open GroupScheme.TorusPointsTensorGalois Langlands.Algebra.SeparableTensor Multiplicative
open ClassFieldTheory.Global.TensorUnitShapiro Langlands.Algebra Langlands.LocalClassField
open scoped _root_.CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local instance : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩

/-- The sign of a nonzero real number, as a complex unit. -/
def realSignHom : ℝˣ →* ℂˣ where
  toFun t := if 0 < (t : ℝ) then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    simp only [Units.val_mul]
    rcases lt_or_gt_of_ne a.ne_zero with ha | ha <;>
      rcases lt_or_gt_of_ne b.ne_zero with hb | hb
    · rw [ite_eq_left (mul_pos_of_neg_of_neg ha hb), ite_eq_right ha.not_gt,
        ite_eq_right hb.not_gt]
      simp
    · rw [ite_eq_right (mul_neg_of_neg_of_pos ha hb).not_gt, ite_eq_right ha.not_gt,
        ite_eq_left hb]
      simp
    · rw [ite_eq_right (mul_neg_of_pos_of_neg ha hb).not_gt, ite_eq_left ha,
        ite_eq_right hb.not_gt]
      simp
    · rw [ite_eq_left (mul_pos ha hb), ite_eq_left ha, ite_eq_left hb]
      simp

/-- `realSignHom` is `1` on positive and `-1` on negative reals. -/
theorem realSignHom_apply (t : ℝˣ) :
    realSignHom t = if 0 < (t : ℝ) then 1 else -1 := rfl

variable (E : Type) [Field E] [Algebra ℝ E] [FiniteDimensional ℝ E]
  (h₂ : Module.finrank ℝ E = 2) (τ : E →ₐ[ℝ] ℂ)

local notation "T" => WeilGm.normOneCommGroupScheme (CommRingCat.of ℝ) E
local notation "inc" => affinePointsTarget (WeilGm.normOne (CommRingCat.of ℝ) E)
  (WeilGm.normOneι (CommRingCat.of ℝ) E) (CommAlgCat.of ℝ ℂ)
local notation "units" => WeilGm.affineUnitsEquiv (CommRingCat.of ℝ) E (CommAlgCat.of ℝ ℂ)
local notation "pt" => normOneCoordinate ℝ E ℂ τ

local instance realNormOneComm : IsCommMonObj (T).X := (T).comm

include h₂ τ in
/-- Over the reals the norm sign is the sign. -/
theorem real_normSign (t : ℝˣ) : normSign E t = ((realSignHom t : ℂˣ) : ℂ) := by
  unfold normSign
  rw [realSignHom_apply]
  by_cases ht : 0 < (t : ℝ)
  · rw [ite_eq_left ((real_norm_mem E h₂ τ t).mpr ht), ite_eq_left ht, Units.val_one]
  · rw [ite_eq_right (fun h => ht ((real_norm_mem E h₂ τ t).mp h)), ite_eq_right ht,
      Units.val_neg, Units.val_one]

/-- Every class is a norm boundary. -/
theorem real_exists_normBoundary (c : NormOneH1 ℝ E ℂ) :
    ∃ t : ℝˣ, IsNormBoundary ℝ E ℂ t c := by
  obtain ⟨e, he, -⟩ := normBoundary ℝ E ℂ
  obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (e.symm c)
  exact ⟨t, (he t c).mp (by rw [ht, MulEquiv.apply_symm_apply])⟩

include h₂ τ in
/-- A character is the norm character exactly when it takes each norm boundary to the
sign of the scalar. -/
theorem real_isNormCharacter_iff (χ : NormOneH1 ℝ E ℂ →* ℂˣ) :
    IsNormCharacter ℝ E ℂ χ ↔ ∀ t c, IsNormBoundary ℝ E ℂ t c → χ c = realSignHom t := by
  refine forall₂_congr fun t c => imp_congr_right fun _ => ?_
  rw [real_normSign E h₂ τ, Units.val_inj]

include h₂ in
/-- Conjugation sends the `τ`-coordinate `u` of a norm-one point to `conj(u)⁻¹`. -/
theorem real_coordinate_conj (w : affinePoints (T).toGrp (CommAlgCat.of ℝ ℂ)) :
    ((pt (Complex.conjAe • w) : ℂˣ) : ℂ) = starRingEnd ℂ (((pt w)⁻¹ : ℂˣ) : ℂ) := by
  have hinc : inc (Complex.conjAe • w) = Complex.conjAe • inc w := by
    change (_ ≫ w) ≫ (WeilGm.normOneι (CommRingCat.of ℝ) E).hom.hom = _ ≫ w ≫ _
    rw [Category.assoc]
  have hn := splitWeilPoint_norm ℝ E ℂ h₂ τ (inc w) (real_conj_embedding_ne E h₂ τ)
  rw [tensorNormUnits_normOne] at hn
  have hp : splitWeilPoint ℝ E ℂ τ (inc w) (Complex.conjAe.symm.toAlgHom.comp τ) =
      (pt w)⁻¹ :=
    eq_inv_of_mul_eq_one_left hn.symm
  change ((splitWeilPoint ℝ E ℂ τ (inc (Complex.conjAe • w)) τ : ℂˣ) : ℂ) = _
  rw [hinc, splitWeilPoint_smul, hp]
  rfl

include h₂ in
/-- The `τ`-coordinate at conjugation of any cocycle is a real unit. -/
theorem real_coordinate_exists
    (z : Cocycle (ℂ ≃ₐ[ℝ] ℂ) (affinePoints (T).toGrp (CommAlgCat.of ℝ ℂ))) :
    ∃ r : ℝˣ, pt (z.val Complex.conjAe) = Units.map (algebraMap ℝ ℂ).toMonoidHom r := by
  have h := z.property Complex.conjAe Complex.conjAe
  rw [Real.conjAe_mul_self, Rigid.cocycle_one] at h
  have h1 := congrArg (fun x => ((pt x : ℂˣ) : ℂ)) h
  simp only [map_one, map_mul, Units.val_one, Units.val_mul] at h1
  rw [real_coordinate_conj E h₂ τ, Units.val_inv_eq_inv_val, map_inv₀] at h1
  set u := pt (z.val Complex.conjAe)
  have hc0 : starRingEnd ℂ (u : ℂ) ≠ 0 := (map_ne_zero _).mpr u.ne_zero
  rw [eq_mul_inv_iff_mul_eq₀ hc0, one_mul] at h1
  have hre : ((u : ℂ).re : ℂ) = u := Complex.conj_eq_iff_re.mp h1
  have hr0 : (u : ℂ).re ≠ 0 := fun h0 => u.ne_zero (by rw [← hre, h0, Complex.ofReal_zero])
  refine ⟨Units.mk0 _ hr0, Units.ext ?_⟩
  rw [Units.coe_map, Units.val_mk0]
  exact hre.symm

/-- The two coordinate conventions agree on the tensor product. -/
theorem tensorEmbeddingEquiv_eq_embeddingEvaluation [Algebra E ℂ] [IsScalarTower ℝ E ℂ]
    (y : E ⊗[ℝ] ℂ) (υ : E →ₐ[ℝ] ℂ) :
    tensorEmbeddingEquiv ℝ E ℂ y υ =
      embeddingEvaluation ℝ E ℂ (TensorProduct.comm ℝ E ℂ y) υ := by
  induction y using TensorProduct.inductionOn with
  | tmul b x => rfl
  | add x y hx hy => rw [map_add, Pi.add_apply, hx, hy, map_add, map_add, Pi.add_apply]

/-- In the statement's coordinates, the evaluation at `τ` is the point coordinate. -/
theorem embeddingEvaluation_normOneCoordinate
    (w : affinePoints (T).toGrp (CommAlgCat.of ℝ ℂ)) :
    embeddingEvaluation ℝ E ℂ ((TensorProduct.comm ℝ E ℂ) (units (inc w)).val) τ =
      ((pt w : ℂˣ) : ℂ) := by
  let : Algebra E ℂ := τ.toRingHom.toAlgebra
  let : IsScalarTower ℝ E ℂ := IsScalarTower.of_algebraMap_eq' τ.comp_algebraMap.symm
  exact (tensorEmbeddingEquiv_eq_embeddingEvaluation E (units (inc w)).val τ).symm

/-- `Langlands.Endoscopy.LocalDuality.RealQuadraticPairingStatement` holds. -/
theorem realQuadraticPairing : RealQuadraticPairingStatement := by
  intro E _ _ _ h₂ A R T₀ j
  have τ₀ : E →ₐ[ℝ] ℂ := IsAlgClosed.lift
  obtain ⟨e, he, -⟩ := normBoundary ℝ E ℂ
  refine ⟨?_, fun τ χ => ⟨?_, ?_⟩⟩
  · -- existence and uniqueness of the norm character
    have hN : (Units.map (Algebra.norm ℝ (S := E))).range ≤ realSignHom.ker := by
      intro t ht
      rw [MonoidHom.mem_ker, realSignHom_apply, ite_eq_left ((real_norm_mem E h₂ τ₀ t).mp ht)]
    refine ⟨(QuotientGroup.lift _ realSignHom hN).comp e.symm.toMonoidHom, ?_, ?_⟩
    · refine (real_isNormCharacter_iff E h₂ τ₀ _).mpr fun t c hc => ?_
      rw [← (he t c).mpr hc]
      change QuotientGroup.lift _ realSignHom hN (e.symm (e (QuotientGroup.mk t))) = _
      rw [MulEquiv.symm_apply_apply, QuotientGroup.lift_mk]
    · intro χ hχ
      refine MonoidHom.ext fun c => ?_
      obtain ⟨t, hc⟩ := real_exists_normBoundary E c
      rw [(real_isNormCharacter_iff E h₂ τ₀ χ).mp hχ t c hc]
      change _ = QuotientGroup.lift _ realSignHom hN (e.symm c)
      rw [← (he t c).mpr hc, MulEquiv.symm_apply_apply, QuotientGroup.lift_mk]
  · -- the cocharacter formula
    rw [real_isNormCharacter_iff E h₂ τ χ]
    constructor
    · intro h c v
      obtain ⟨t, hc⟩ := real_exists_normBoundary E c
      rw [hasRealNormValue_iff_sign E h₂ τ hc v, h t c hc, realSignHom_apply, eq_comm]
    · intro h t c hc
      have hv := (h c (χ c)).mp rfl
      rw [hasRealNormValue_iff_sign E h₂ τ hc] at hv
      exact hv
  · -- the sign of the conjugation coordinate of any representative
    rw [real_isNormCharacter_iff E h₂ τ χ]
    constructor
    · intro h c z hz hzc
      obtain ⟨r, hr⟩ := real_coordinate_exists E h₂ τ z
      refine ⟨r, ?_, ?_⟩
      · rw [embeddingEvaluation_normOneCoordinate E τ, hr]
        rfl
      · exact h r c (real_boundary_of_coordinate E h₂ τ z hzc r hr)
    · intro h t c hc
      obtain ⟨-, -, z, hz, hzc, -⟩ := id hc
      obtain ⟨r, hr, hχ⟩ := h c z hz hzc
      have hs : normOneCoordinate ℝ E ℂ τ (z.val Complex.conjAe) =
          Units.map (algebraMap ℝ ℂ).toMonoidHom r := by
        apply Units.ext
        rw [← embeddingEvaluation_normOneCoordinate E τ]
        exact hr
      have hb := (real_normBoundary_iff E h₂ τ hc r).mp
        (real_boundary_of_coordinate E h₂ τ z hzc r hs)
      rw [hχ, realSignHom_apply]
      exact if_congr hb.symm rfl rfl

end Langlands.Endoscopy.LocalDuality
