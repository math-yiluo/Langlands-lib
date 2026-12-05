import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels

/-! # Compactness of `K_∞` on the slice `|ν| = 1`

For the Harris similitude group `G(ℝ)` and Kottwitz's homomorphism `h₀`, the centralizer
`K_∞` of `h₀` consists of similitudes with positive multiplier, and its intersection with the
slice `|ν| = 1` is compact. Both facts come from the positivity of the involution
`x ↦ h₀(i)⁻¹ x* h₀(i)` of `ℝ ⊗_ℚ A`. -/

noncomputable section

open Topology Bornology
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

universe u v w

section LevelSet

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [ProperSpace W]

/-- In a proper real normed space, a continuous function that is positive away from `0`
and homogeneous of degree two has compact level sets. -/
theorem isCompact_setOf_eq_of_homogeneous (q : W → ℝ) (hq : Continuous q)
    (hpos : ∀ x, x ≠ 0 → 0 < q x) (hhom : ∀ (t : ℝ) (x : W), q (t • x) = t ^ 2 * q x)
    (c : ℝ) : IsCompact {x | q x = c} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hq continuous_const) ?_
  rcases subsingleton_or_nontrivial W with hW | hW
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨0, fun x _ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Subsingleton.elim x 0, norm_zero]
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere (0 : W) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hq.continuousOn
  have hy₀' : y₀ ≠ 0 := by
    intro h
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hy₀
    exact zero_ne_one hy₀
  have hm : 0 < q y₀ := hpos y₀ hy₀'
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max 1 (c / q y₀), fun x hx => ?_⟩
  change q x = c at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero]
    exact le_trans zero_le_one (le_max_left _ _)
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : W) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
  have hle : q y₀ ≤ q (‖x‖⁻¹ • x) := hmin hu
  have hxu : x = ‖x‖ • (‖x‖⁻¹ • x) := by
    rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
  have hqx : q x = ‖x‖ ^ 2 * q (‖x‖⁻¹ • x) := by
    conv_lhs => rw [hxu]
    exact hhom _ _
  have hsq : ‖x‖ ^ 2 * q y₀ ≤ c := by
    rw [← hx, hqx]
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  by_cases h1 : ‖x‖ ≤ 1
  · exact le_trans h1 (le_max_left _ _)
  · rw [not_le] at h1
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ hm]
    have hstep : ‖x‖ * q y₀ ≤ ‖x‖ ^ 2 * q y₀ := by
      have := mul_nonneg (mul_nonneg hnx.le (sub_nonneg.mpr h1.le)) hm.le
      nlinarith
    linarith
end LevelSet

open Algebra NumberField

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "K∞" => D.archimedeanCentralizer C

/-- The linear form `y ↦ tr_ℝ(x ↦ y x)` on `ℝ ⊗_ℚ A`. -/
def regularTrace : (ℝ ⊗[ℚ] A) →ₗ[ℝ] ℝ :=
  LinearMap.trace ℝ (ℝ ⊗[ℚ] A) ∘ₗ LinearMap.mul ℝ (ℝ ⊗[ℚ] A)

theorem regularTrace_apply (y : ℝ ⊗[ℚ] A) :
    regularTrace (A := A) y = LinearMap.trace ℝ (ℝ ⊗[ℚ] A) (LinearMap.mulLeft ℝ y) :=
  rfl

/-- The quadratic form `x ↦ tr_ℝ(τ(x) x)` of the twisted involution `τ` of Kottwitz's
homomorphism `h₀`, where `τ(x) = h₀(i)⁻¹ x* h₀(i)`. -/
def twistTraceForm (x : ℝ ⊗[ℚ] A) : ℝ :=
  regularTrace ((D.realPositiveKottwitzHom C).val.twist x * x)

theorem twistTraceForm_pos {x : ℝ ⊗[ℚ] A} (hx : x ≠ 0) : 0 < twistTraceForm D C x :=
  (D.realPositiveKottwitzHom C).property x hx

theorem twistTraceForm_smul (t : ℝ) (x : ℝ ⊗[ℚ] A) :
    twistTraceForm D C (t • x) = t ^ 2 * twistTraceForm D C x := by
  unfold twistTraceForm
  rw [AlgebraInvolution.apply_smul, smul_mul_smul_comm, map_smul, smul_eq_mul, pow_two]

theorem regularTrace_algebraMap [Module.Finite ℚ A] (r : ℝ) :
    regularTrace (A := A) (algebraMap ℝ (ℝ ⊗[ℚ] A) r) =
      r * Module.finrank ℝ (ℝ ⊗[ℚ] A) := by
  rw [regularTrace_apply]
  have : LinearMap.mulLeft ℝ (algebraMap ℝ (ℝ ⊗[ℚ] A) r) = r • LinearMap.id := by
    ext y
    simp [Algebra.smul_def]
  rw [this, map_smul, LinearMap.trace_id, smul_eq_mul]

/-- On `K_∞`, the twisted involution times the element is the multiplier. -/
theorem twist_mul_self_of_mem (g : G) (hg : g ∈ K∞) :
    (D.realPositiveKottwitzHom C).val.twist (g.1.1 : ℝ ⊗[ℚ] A) * (g.1.1 : ℝ ⊗[ℚ] A) =
      algebraMap ℝ (ℝ ⊗[ℚ] A) (multiplier σ g : ℝ) := by
  set x : ℝ ⊗[ℚ] A := (g.1.1 : ℝ ⊗[ℚ] A)
  set c : ℝ ⊗[ℚ] A := algebraMap ℝ (ℝ ⊗[ℚ] A) (multiplier σ g : ℝ)
  have hcomm := (D.mem_archimedeanCentralizer_iff C g).mp hg
  have hsim : x * D.rationalInvolution.baseChange ℝ x = c :=
    ((D.rationalInvolution.baseChange ℝ).mem_similitudes_iff g.1).mp g.2
  have hinv : ((g.1.1⁻¹ : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) * x = 1 := Units.inv_mul _
  have hσ : D.rationalInvolution.baseChange ℝ x =
      ((g.1.1⁻¹ : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) * c := by
    rw [← hsim, ← mul_assoc, hinv, one_mul]
  have hc : ∀ y : ℝ ⊗[ℚ] A, c * y = y * c := fun y => Algebra.commutes _ y
  have hσx : D.rationalInvolution.baseChange ℝ x * x = c := by
    rw [hσ, mul_assoc, hc, ← mul_assoc, hinv, one_mul]
  have hI : D.kottwitzRealHom C Complex.I * x = x * D.kottwitzRealHom C Complex.I :=
    (hcomm Complex.I).symm
  rw [ComplexHom.twist_apply]
  change D.kottwitzRealHom C (-Complex.I) * D.rationalInvolution.baseChange ℝ x *
      D.kottwitzRealHom C Complex.I * x = c
  rw [mul_assoc _ (D.kottwitzRealHom C Complex.I), hI, ← mul_assoc, mul_assoc _ _ x, hσx,
    mul_assoc, hc, ← mul_assoc]
  change (D.realPositiveKottwitzHom C).val.hom (-Complex.I) *
      (D.realPositiveKottwitzHom C).val.hom Complex.I * c = c
  rw [ComplexHom.hom_neg_I_mul_hom_I, one_mul]

omit [NumberField E] [IsScalarTower E F A] [IsScalarTower ℚ E A] in
include D in
theorem nontrivial_realTensor : Nontrivial (ℝ ⊗[ℚ] A) := by
  have : Module.Finite ℚ A := D.finite_rat
  have : IsSimpleRing A := D.simple
  apply Module.nontrivial_of_finrank_pos (R := ℝ)
  rw [Module.finrank_baseChange]
  exact Module.finrank_pos

/-- **`K_∞` has positive multiplier.** -/
theorem multiplier_pos_of_mem_archimedeanCentralizer (g : G) (hg : g ∈ K∞) :
    0 < (multiplier σ g : ℝ) := by
  have := nontrivial_realTensor D
  have : Module.Finite ℚ A := D.finite_rat
  have hx : (g.1.1 : ℝ ⊗[ℚ] A) ≠ 0 := Units.ne_zero _
  have h1 := twistTraceForm_pos D C hx
  have h2 := twistTraceForm_pos D C (one_ne_zero : (1 : ℝ ⊗[ℚ] A) ≠ 0)
  unfold twistTraceForm at h1 h2
  rw [twist_mul_self_of_mem D C g hg, regularTrace_algebraMap] at h1
  rw [AlgebraInvolution.apply_one, one_mul, ← (algebraMap ℝ (ℝ ⊗[ℚ] A)).map_one,
    regularTrace_algebraMap, one_mul] at h2
  exact pos_of_mul_pos_left h1 h2.le

/-- On `K_∞ ∩ {|ν| = 1}` the multiplier is `1`. -/
theorem multiplier_eq_one_of_mem (g : G) (hg : g ∈ K∞) (hg₁ : g ∈ normOne σ) :
    multiplier σ g = 1 := by
  have hpos := multiplier_pos_of_mem_archimedeanCentralizer D C g hg
  have hsq : (multiplier σ g) ^ 2 = 1 := hg₁
  have hsqR : ((multiplier σ g : ℝ)) ^ 2 = 1 := by
    have := congrArg (fun u : ℝˣ => (u : ℝ)) hsq
    simpa using this
  apply Units.ext
  have : (multiplier σ g : ℝ) = 1 := by nlinarith
  simpa using this

/-- **`K_∞ ∩ {|ν| = 1}` is compact.** -/
theorem isCompact_archimedeanCentralizer_inf_normOne :
    IsCompact (((K∞ ⊓ normOne σ : Subgroup G)) : Set G) := by
  have : Module.Finite ℚ A := D.finite_rat
  let B := ℝ ⊗[ℚ] A
  let : TopologicalSpace B := moduleTopology ℝ B
  have : IsModuleTopology ℝ B := ⟨rfl⟩
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing ℝ B
  have : ContinuousAdd B := IsModuleTopology.toContinuousAdd ℝ B
  let e := coordinateEquiv ℝ (Module.Free.chooseBasis ℚ A)
  have : T2Space B := e.toHomeomorph.isEmbedding.t2Space
  -- the quadratic form is continuous
  have hτ : Continuous (D.realPositiveKottwitzHom C).val.twist.linear :=
    IsModuleTopology.continuous_of_linearMap _
  have hσ : Continuous (D.rationalInvolution.baseChange ℝ).linear :=
    IsModuleTopology.continuous_of_linearMap _
  have htr : Continuous (regularTrace (A := A)) :=
    IsModuleTopology.continuous_of_linearMap _
  have hQ : Continuous (twistTraceForm D C) :=
    htr.comp (hτ.mul continuous_id)
  -- its level set through `1` is compact
  set c := twistTraceForm D C 1
  have hS : IsCompact {x : B | twistTraceForm D C x = c} := by
    have h := isCompact_setOf_eq_of_homogeneous (fun y => twistTraceForm D C (e.symm y))
      (hQ.comp e.symm.continuous)
      (fun y hy => twistTraceForm_pos D C fun h0 => hy (by simpa using congrArg e h0))
      (fun t y => by simp only [map_smul]; exact twistTraceForm_smul D C t _) c
    have : {x : B | twistTraceForm D C x = c} =
        e ⁻¹' {y | twistTraceForm D C (e.symm y) = c} := by
      ext x
      change twistTraceForm D C x = c ↔ twistTraceForm D C (e.symm (e x)) = c
      rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [this]
    exact e.toHomeomorph.isCompact_preimage.mpr h
  have hS' : IsCompact ((D.rationalInvolution.baseChange ℝ).linear ''
      {x : B | twistTraceForm D C x = c}) := hS.image hσ
  -- the embedding of `G` into `(B × Bᵐᵒᵖ) × (ℝ × ℝᵐᵒᵖ)`
  let ι : G → (B × Bᵐᵒᵖ) × (ℝ × ℝᵐᵒᵖ) := fun g =>
    (Units.embedProduct B g.1.1, Units.embedProduct ℝ g.1.2)
  have hι : IsClosedEmbedding ι := by
    have h1 : IsClosedEmbedding (Subtype.val :
        (D.rationalInvolution.baseChange ℝ).similitudes → Bˣ × ℝˣ) :=
      (D.rationalInvolution.isClosed_baseChange_similitudes ℝ).isClosedEmbedding_subtypeVal
    have h2 : IsClosedEmbedding (Prod.map (Units.embedProduct B) (Units.embedProduct ℝ)) :=
      Units.isClosedEmbedding_embedProduct.prodMap Units.isClosedEmbedding_embedProduct
    exact h2.comp h1
  let T : Set ((B × Bᵐᵒᵖ) × (ℝ × ℝᵐᵒᵖ)) :=
    ({x : B | twistTraceForm D C x = c} ×ˢ
      (MulOpposite.op '' ((D.rationalInvolution.baseChange ℝ).linear ''
        {x : B | twistTraceForm D C x = c}))) ×ˢ {Units.embedProduct ℝ 1}
  have hT : IsCompact T :=
    (hS.prod (hS'.image MulOpposite.continuous_op)).prod isCompact_singleton
  -- `K_∞ ∩ {|ν| = 1}` is closed
  have hclosed : IsClosed (((K∞ ⊓ normOne σ : Subgroup G)) : Set G) := by
    refine IsClosed.inter ?_ (isClosed_normOne σ)
    rw [D.archimedeanCentralizer_eq_centralizer C]
    have : T2Space G := D.rationalInvolution.points_t2Space ℝ
    exact Set.isClosed_centralizer _
  refine (hι.isCompact_preimage hT).of_isClosed_subset hclosed ?_
  intro g hg
  obtain ⟨hgK, hg₁⟩ := hg
  have hν : multiplier σ g = 1 := multiplier_eq_one_of_mem D C g hgK hg₁
  have hmem : twistTraceForm D C (g.1.1 : B) = c := by
    unfold twistTraceForm
    rw [twist_mul_self_of_mem D C g hgK, hν, Units.val_one, _root_.map_one]
    change regularTrace 1 = regularTrace ((D.realPositiveKottwitzHom C).val.twist 1 * 1)
    rw [AlgebraInvolution.apply_one, one_mul]
  have hinv : ((g.1.1⁻¹ : Bˣ) : B) = D.rationalInvolution.baseChange ℝ (g.1.1 : B) := by
    have hsim : (g.1.1 : B) * D.rationalInvolution.baseChange ℝ (g.1.1 : B) =
        algebraMap ℝ B (multiplier σ g : ℝ) :=
      ((D.rationalInvolution.baseChange ℝ).mem_similitudes_iff g.1).mp g.2
    rw [hν, Units.val_one, _root_.map_one] at hsim
    rw [← mul_one ((g.1.1⁻¹ : Bˣ) : B), ← hsim, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨⟨hmem, ?_⟩, ?_⟩
  · refine ⟨D.rationalInvolution.baseChange ℝ (g.1.1 : B), ⟨(g.1.1 : B), hmem, rfl⟩, ?_⟩
    change MulOpposite.op _ = MulOpposite.op ((g.1.1⁻¹ : Bˣ) : B)
    rw [hinv]
  · change Units.embedProduct ℝ g.1.2 = Units.embedProduct ℝ 1
    exact congrArg _ hν

end Langlands.Shimura.KottwitzReal
