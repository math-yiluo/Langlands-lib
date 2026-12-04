import Langlands.AllField.LocalField.SmoothCharacterNormProof
import Langlands.Covering.KazhdanPatterson.CoverQuasicuspidalUnitarization
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.CoverCenter
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProduct
import Langlands.Representation.Unitary.CentralUnitarizer

/-! # Central unitarization by a determinant twist -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)
open scoped commutatorElement NNReal

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

local notation "T" => LocalFieldData.ofInstances F

/-- Normalized determinant order, restricted to the actual centre of the cover. -/
def kpCentralDeterminantOrder : Subgroup.center σ.Extension →* Multiplicative ℤ :=
  (T).ordUnits.comp ((GeneralLinear.determinant.comp (projection σ)).comp
    (Subgroup.center σ.Extension).subtype)

/-- The order-zero subgroup of the actual centre is compact in positive rank. -/
theorem isCompact_kpCentralDeterminantOrder_ker (hr : 0 < r) (hn : (n : F) ≠ 0) :
    letI := D.topology
    IsCompact ((kpCentralDeterminantOrder σ).ker : Set (Subgroup.center σ.Extension)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : T2Space σ.Extension := D.t2Space
  let C := (GeneralLinear.scalar (n := r)) '' {a : Fˣ | (T).normalizedAbs (a : F) = 1}
  have hC : IsCompact C :=
    (T).isCompact_normalizedAbs_eq_one_units.image GeneralLinear.scalarContinuous.continuous
  have hclosed : IsClosed (Subgroup.center σ.Extension : Set σ.Extension) := by
    have heq : (Subgroup.center σ.Extension : Set σ.Extension) =
        ⋂ y : σ.Extension, {z | y * z = z * y} := by
      ext z
      simp only [SetLike.mem_coe, Subgroup.mem_center_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    exact isClosed_iInter fun y => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)
  have hcompact := hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((isProperMap_projection σ D hn).isCompact_preimage hC)
  convert hcompact using 1
  ext z
  change kpCentralDeterminantOrder σ z = 1 ↔ projection σ z.val ∈ C
  have hz := σ.right_mem_center z.property
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨a, ha⟩ := hz
  change GeneralLinear.scalar a = projection σ z.val at ha
  have hd : GeneralLinear.determinant (GeneralLinear.scalar (n := r) a) = a ^ r := by
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  change (T).ordUnits (GeneralLinear.determinant (projection σ z.val)) = 1 ↔ _
  rw [← ha, hd, map_pow]
  constructor
  · intro h
    have h' := congrArg Multiplicative.toAdd h
    rw [toAdd_pow, LocalFieldData.ordUnits_apply, nsmul_eq_mul] at h'
    have hzero : (r : ℤ) * (T).ord (a : F) = 0 := h'
    exact ⟨a, ((T).ord_eq_zero_iff_normalizedAbs a).mp
      ((mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hr.ne')), rfl⟩
  · rintro ⟨b, hb, hba⟩
    have hab := (GeneralLinear.scalarEmbedding (R := F) hr).injective hba
    have ho := ((T).ord_eq_zero_iff_normalizedAbs a).mpr (hab ▸ hb)
    rw [show (T).ordUnits a = 1 from Multiplicative.toAdd.injective ho, one_pow]

/-- The `n`-th power of a lift of a scalar uniformizer is central and has
normalized determinant order `r * n`. -/
theorem exists_kpCentralDeterminantOrder_uniformizer :
  ∃ z : Subgroup.center σ.Extension,
    (kpCentralDeterminantOrder σ z).toAdd = (r * n : ℕ) := by
  obtain ⟨z, hz⟩ := exists_center_kpDeterminantOrder_eq σ
  refine ⟨z, ?_⟩
  change (kpDeterminantOrder σ z.val).toAdd = ((r * n : ℕ) : ℤ)
  simpa only [Nat.cast_mul, toAdd_ofAdd] using congrArg Multiplicative.toAdd hz

private theorem norm_eq_one_at_central_uniformizer
    (z₀ : Subgroup.center σ.Extension)
    (hz₀ : (kpCentralDeterminantOrder σ z₀).toAdd ≠ 0)
    (χ : Subgroup.center σ.Extension →* ℂˣ) :
    ∃ s : ℝ, ‖(kpRealPowerCharacter (projection σ) s z₀.val : ℂ) * (χ z₀ : ℂ)‖ = 1 := by
  let d := GeneralLinear.determinant (projection σ z₀.val)
  let b := LocalField.residueNormalizedAbsoluteValue F (d : F)
  let a := ‖(χ z₀ : ℂ)‖
  have hbp : 0 < b := (LocalField.residueNormalizedAbsoluteValue F).pos d.ne_zero
  have hbo : b ≠ 1 := by
    intro hb
    have ho : FML.ord F (d : F) = (((T).ord (d : F) : ℤ) : WithTop ℤ) :=
      FML.ord_of_ne_zero F d.ne_zero
    have hh := LocalField.residueNormalizedAbsoluteValue_of_ord_eq F ho
    change b = _ at hh
    rw [hb] at hh
    have hq : (1 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
      exact_mod_cast LocalField.residueCardinality_gt_one F
    apply hz₀
    change (T).ord (d : F) = 0
    have he := (zpow_right_injective₀ (lt_trans zero_lt_one hq) hq.ne') (hh.symm.trans (zpow_zero _).symm)
    omega
  have hap : 0 < a := norm_pos_iff.mpr (χ z₀).ne_zero
  have hl := Real.log_ne_zero_of_pos_of_ne_one hbp hbo
  refine ⟨-Real.log a / Real.log b, ?_⟩
  rw [norm_mul, coe_kpRealPowerCharacter, Complex.norm_real, Real.norm_eq_abs]
  change |b ^ (-Real.log a / Real.log b)| * a = 1
  rw [abs_of_pos (Real.rpow_pos_of_pos hbp _), Real.rpow_def_of_pos hbp]
  rw [show Real.log b * (-Real.log a / Real.log b) = -Real.log a by field_simp,
    Real.exp_neg, Real.exp_log hap, inv_mul_cancel₀ hap.ne']

/-- Every prescribed smooth scalar character on the actual centre becomes unitary after a
real power of the covered determinant absolute value. -/
theorem exists_kpRealPowerCharacter_unitaryCentralCharacter
    (hr : 0 < r) (hn : (n : F) ≠ 0) :
    letI := D.topology
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ σ.Extension V)
      (χ : Subgroup.center σ.Extension →* ℂˣ)
      (_ : IsOpen (χ.ker : Set (Subgroup.center σ.Extension)))
      (_ : ∀ (z : Subgroup.center σ.Extension) (x : V), ρ z x = (χ z : ℂ) • x),
      ∃ s : ℝ, Nonempty (UnitaryCentralCharacter
        (Langlands.twist (kpRealPowerCharacter (projection σ) s) ρ)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro V _ _ ρ χ hχ hact
  let δ := kpCentralDeterminantOrder σ
  have hn' : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simp))
  have hm : r * n ≠ 0 := Nat.mul_ne_zero hr.ne' hn'.ne'
  obtain ⟨z₀, hz₀⟩ := exists_kpCentralDeterminantOrder_uniformizer σ
  obtain ⟨s, hs⟩ := norm_eq_one_at_central_uniformizer σ z₀
    (by rw [hz₀]; exact_mod_cast hm) χ
  let ν := kpRealPowerCharacter (projection σ) s
  let χ' := (ν.comp (Subgroup.center σ.Extension).subtype) * χ
  have hν : IsOpen (ν.ker : Set σ.Extension) :=
    isOpen_ker_kpRealPowerCharacter (projection σ) D.continuous_projection s
  have hχ' : IsOpen (χ'.ker : Set (Subgroup.center σ.Extension)) := by
    apply Subgroup.isOpen_mono (H₁ := (ν.comp (Subgroup.center σ.Extension).subtype).ker ⊓ χ.ker)
      ?_ ((hν.preimage continuous_subtype_val).inter hχ)
    intro z hz
    change ν z.val * χ z = 1
    change ν z.val = 1 ∧ χ z = 1 at hz
    rw [hz.1, hz.2, one_mul]
  let f := PositiveCharacter.normCharacter χ'
  have hunit (z : Subgroup.center σ.Extension) : f z = 1 ↔ ‖(χ' z : ℂ)‖ = 1 := by
    rw [← Units.val_inj, ← NNReal.coe_inj]
    rfl
  have hf₀ : f z₀ = 1 := (hunit z₀).mpr hs
  refine ⟨s, ⟨⟨χ', hχ', ?_, fun z x => ?_⟩⟩⟩
  · intro z
    let k := (δ z).toAdd
    have hzδ : z ^ (r * n) * (z₀ ^ k)⁻¹ ∈ δ.ker := by
      apply Multiplicative.toAdd.injective
      change (δ (z ^ (r * n) * (z₀ ^ k)⁻¹)).toAdd = 0
      rw [map_mul, map_inv, map_pow, map_zpow, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_zpow,
        show (δ z₀).toAdd = (r * n : ℕ) from hz₀, nsmul_eq_mul, zsmul_eq_mul]
      change (↑(r * n) : ℤ) * k + -(k * ↑(r * n)) = 0
      ring
    have hf := PositiveCharacter.eq_one_on_compact f
      (PositiveCharacter.isOpen_ker_normCharacter χ' hχ') δ.ker
      (isCompact_kpCentralDeterminantOrder_ker σ D hr hn) ⟨_, hzδ⟩
    change f (z ^ (r * n) * (z₀ ^ k)⁻¹) = 1 at hf
    rw [map_mul, map_inv, map_pow, map_zpow, hf₀, one_zpow, inv_one, mul_one] at hf
    apply (hunit z).mp
    exact nnrealUnits_eq_one_of_pow_eq_one hm hf
  · change (ν z.val : ℂ) • ρ z x = ((ν z.val : ℂ) * (χ z : ℂ)) • x
    rw [hact, smul_smul]

end Langlands.KazhdanPatterson
