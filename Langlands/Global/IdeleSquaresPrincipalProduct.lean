import Langlands.Global.NormOneIdeleClassCompact
import Langlands.Global.PositiveRealIdeles
import Langlands.Global.PrincipalAdelesDiscreteProof

/-!
# A closed product of principal ideles and squares

For rational ideles, the product of the square subgroup with a subgroup
of principal ideles containing the principal squares is closed. Compact
representatives for the norm-one idele class group give compact
representatives for square factors in any bounded positive norm band.
-/

noncomputable section

open NumberField Set Topology
open scoped NNReal Pointwise

namespace Langlands.Global.NormOneIdeleClass

open Langlands.ClassFieldTheory.Global

private theorem isClosed_of_le_principal (P : Subgroup (Ideles ℚ))
    (hP : P ≤ principalIdeles ℚ) : IsClosed (P : Set (Ideles ℚ)) := by
  let Z : Set (Adeles ℚ) := Units.val '' (P : Set (Ideles ℚ))
  have hZ : Z ⊆ principalAdeles ℚ := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, rfl⟩ := hP hx
    exact ⟨(q : ℚ), rfl⟩
  let Y : Set (principalAdeles ℚ) := Subtype.val ⁻¹' Z
  have : DiscreteTopology (principalAdeles ℚ) := principalAdeles_discreteTopology ℚ
  have hY : IsClosed Y := isClosed_discrete _
  have heq : (Subtype.val : principalAdeles ℚ → Adeles ℚ) '' Y = Z :=
    Set.image_preimage_eq_of_subset (fun z hz => ⟨⟨z, hZ hz⟩, rfl⟩)
  have hZ' : IsClosed Z := heq ▸
    (principalAdeles_isClosed ℚ).isClosedEmbedding_subtypeVal.isClosedMap Y hY
  have hpre : (Units.val : Ideles ℚ → Adeles ℚ) ⁻¹' Z = P :=
    Set.preimage_image_eq _ Units.val_injective
  rw [← hpre]
  exact hZ'.preimage Units.continuous_val

set_option maxHeartbeats 1100000 in
/-- Multiplying idele squares by a subgroup between the principal squares and
the principal ideles gives a closed subgroup of the rational ideles. -/
theorem isClosed_sup_squares (P : Subgroup (Ideles ℚ)) (hP : P ≤ principalIdeles ℚ)
    (hprincipal : ∀ a : ℚˣ, diagonalUnits ℚ a ^ 2 ∈ P) :
    IsClosed ((P ⊔ (powMonoidHom (α := Ideles ℚ) 2).range : Subgroup (Ideles ℚ)) :
      Set (Ideles ℚ)) := by
  let abs := IdeleAbsoluteValue.full ℚ
  let height (x : Ideles ℚ) : ℝ := ((abs x : ℝ≥0) : ℝ)
  have hcont : Continuous height := NNReal.continuous_coe.comp (Units.continuous_val.comp abs.continuous)
  have hheight_pos (x : Ideles ℚ) : 0 < height x := by
    exact_mod_cast pos_iff_ne_zero.mpr (abs x).ne_zero
  obtain ⟨C, hC, _, hcover⟩ := exists_isCompact_fundamentalSet ℚ
  apply isClosed_of_closure_subset
  intro x hx
  let l := Real.sqrt (height x) / 2
  let r := Real.sqrt (height x) + 1
  have hlpos : 0 < l := div_pos (Real.sqrt_pos.mpr (hheight_pos x)) (by norm_num)
  have hsqrt := Real.sq_sqrt (le_of_lt (hheight_pos x))
  have hpos := Real.sqrt_pos.mpr (hheight_pos x)
  let D := height ⁻¹' Set.Ioo (l ^ 2) (r ^ 2)
  have hxD : x ∈ D := by
    change l ^ 2 < height x ∧ height x < r ^ 2
    dsimp [l, r]
    constructor <;> nlinarith
  have hD : D ∈ 𝓝 x := (isOpen_Ioo.preimage hcont).mem_nhds hxD
  let lift (a : Set.Icc l r) : {y : ℝ // 0 < y} := ⟨a, hlpos.trans_le a.property.1⟩
  let pos := Nonneg.unitsHomeomorphPos ℝ
  let scale (a : Set.Icc l r) := PositiveRealIdeles.full ℚ (pos.symm (lift a))
  have hscale : Continuous scale := (PositiveRealIdeles.full ℚ).continuous.comp
    (pos.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have : CompactSpace (Set.Icc l r) := isCompact_iff_compactSpace.mp isCompact_Icc
  let K := Set.range scale * C
  have hK : IsCompact K := (isCompact_range hscale).mul hC
  let W : Set (Ideles ℚ) := (P : Set (Ideles ℚ)) * ((fun z : Ideles ℚ => z ^ 2) '' K)
  have hW : IsClosed W := (isClosed_of_le_principal P hP).mul_right_of_isCompact
    (hK.image (continuous_id.pow 2))
  have hsub :
      (↑(P ⊔ (powMonoidHom (α := Ideles ℚ) 2).range) : Set (Ideles ℚ)) ∩ D ⊆ W := by
    rintro y ⟨hy, hyD⟩
    obtain ⟨p, hp, z, ⟨s, hz⟩, hy_eq⟩ := Subgroup.mem_sup_of_normal_right.mp hy
    change s ^ (2 : ℕ) = z at hz
    rw [← hz] at hy_eq
    subst y
    have hp1 : abs p = 1 := by
      obtain ⟨a, rfl⟩ := hP hp
      exact IdeleAbsoluteValue.full_diagonalUnits ℚ a
    have hheight : height (p * s ^ 2) = height s ^ 2 := by
      have h : abs (p * s ^ 2) = abs s ^ 2 := by
        rw [map_mul abs, hp1, one_mul, map_pow abs]
      simpa only [height, Units.val_pow_eq_pow_val, NNReal.coe_pow] using
        congrArg (fun u : ℝ≥0ˣ => ((u : ℝ≥0) : ℝ)) h
    change l ^ 2 < height (p * s ^ 2) ∧ height (p * s ^ 2) < r ^ 2 at hyD
    rw [hheight] at hyD
    have hr : 0 < r := by dsimp [r]; positivity
    have hs : height s ∈ Set.Icc l r :=
      ⟨le_of_lt (lt_of_pow_lt_pow_left₀ 2 (le_of_lt (hheight_pos s)) hyD.1),
        le_of_lt (lt_of_pow_lt_pow_left₀ 2 (le_of_lt hr) hyD.2)⟩
    let a := scale ⟨height s, hs⟩
    have ha : abs a = abs s := by
      change IdeleAbsoluteValue.full ℚ (PositiveRealIdeles.full ℚ _) = _
      erw [PositiveRealIdeles.absoluteValue_full, Module.finrank_self, pow_one]
      apply pos.injective
      rw [Homeomorph.apply_symm_apply]
      rfl
    have hn : a⁻¹ * s ∈ normOneIdeles ℚ := by
      change abs (a⁻¹ * s) = 1
      rw [map_mul, map_inv, ha, inv_mul_cancel]
    obtain ⟨q, hq⟩ := hcover (a⁻¹ * s) hn
    let s₀ := a * (diagonalUnits ℚ q * (a⁻¹ * s))
    have hs₀ : s₀ ∈ K := Set.mul_mem_mul ⟨_, rfl⟩ hq
    have hs₀eq : s₀ = diagonalUnits ℚ q * s := by
      dsimp only [s₀]
      rw [← mul_assoc, mul_comm a, mul_assoc, mul_inv_cancel_left]
    refine ⟨p * (diagonalUnits ℚ q ^ 2)⁻¹, P.mul_mem hp (P.inv_mem (hprincipal q)),
      s₀ ^ 2, ⟨s₀, hs₀, rfl⟩, ?_⟩
    change (p * (diagonalUnits ℚ q ^ 2)⁻¹) * s₀ ^ 2 = p * s ^ 2
    rw [hs₀eq, mul_pow, mul_assoc, inv_mul_cancel_left]
  have hxW : x ∈ closure W := by
    apply mem_closure_iff_nhds'.mpr
    intro N hN
    obtain ⟨z, hz⟩ := mem_closure_iff_nhds'.mp hx (N ∩ D) (Filter.inter_mem hN hD)
    exact ⟨⟨z, hsub ⟨z.property, hz.2⟩⟩, hz.1⟩
  rw [hW.closure_eq] at hxW
  obtain ⟨p, hp, _, ⟨s, _, rfl⟩, rfl⟩ := hxW
  exact Subgroup.mul_mem_sup hp ⟨s, rfl⟩

end Langlands.Global.NormOneIdeleClass
