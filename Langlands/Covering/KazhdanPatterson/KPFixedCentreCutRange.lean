import Langlands.Covering.KazhdanPatterson.KPFixedCentreCutAction
import Langlands.Analysis.HilbertSumTraceProof
import Langlands.Representation.Exponents.Central

/-! # The trace of a cutoff test on the central character space -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.KPTraceCentralTest

open MeasureTheory Set Analysis.OperatorIdeals
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {Γ : Subgroup G} (t : KPTraceCentralTest Γ)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (R : Representation ℂ G E)
local notation "Z" => Subgroup.center G

/-- Central averaging on vectors before division by the central quotient volume. -/
def cutVector (y : E) : E :=
  ∫ z : Z, t.w z • ((t.ω z : ℂ) • R z.val⁻¹ y) ∂t.μ

variable [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  (hb : ∀ g, Continuous (R g)) (hc : ∀ y, Continuous fun g => R g y)
  (hΓ : ∀ z : Subgroup.center G, z.val ∈ Γ → ∀ y, R z.val y = y)

omit [CompleteSpace E] [IsTopologicalGroup G] [T2Space G] [BorelSpace G] in
include hb in
theorem closed_characterSpace : IsClosed ((centralCharacterSpace R t.ω 1).toSubmodule : Set E) := by
  have he : ((centralCharacterSpace R t.ω 1).toSubmodule : Set E) =
      ⋂ z : Z, {y : E | R z.val y = (t.ω z : ℂ) • y} := by
    ext y
    rw [Set.mem_iInter]
    exact mem_centralCharacterSpace_one R t.ω y
  rw [he]
  exact isClosed_iInter fun z => isClosed_eq (hb z.val) (continuous_const.smul continuous_id)

include hb hc hΓ in
/-- Every averaged vector has central character `t.ω`. -/
theorem cutVector_mem [DiscreteTopology (Γ.subgroupOf Z)] (y : E) :
    t.cutVector R y ∈ centralCharacterSpace R t.ω 1 := by
  let := t.finite
  let := t.invariant
  let U := fun z : Z => (t.ω z : ℂ) • R z.val⁻¹ y
  have hU : Continuous U := (Units.continuous_val.comp t.continuous_char).smul
    ((hc y).comp continuous_subtype_val.inv)
  have hi : Integrable (fun z => t.w z • U z) t.μ :=
    (t.cutoff.1.smul hU).integrable_of_hasCompactSupport t.cutoff.2.1.smul_right
  have hinv (a : Γ.subgroupOf Z) (z : Z) : U (a.val * z) = U z := by
    unfold U
    rw [map_mul, t.trivial a.val a.property, one_mul, Subgroup.coe_mul, mul_inv_rev, map_mul,
      Module.End.mul_apply, show R a.val.val⁻¹ y = y from hΓ (a.val⁻¹) (Γ.inv_mem a.property) y]
  rw [mem_centralCharacterSpace_one]
  intro x
  let X : E →L[ℂ] E := ⟨R x.val, hb x.val⟩
  let w := fun z : Z => t.w (z * x)
  have hw : kpTraceCutoff (Γ.subgroupOf Z) w := by
    refine ⟨t.cutoff.1.comp (continuous_id.mul continuous_const),
      t.cutoff.2.1.comp_homeomorph (Homeomorph.mulRight x), ?_⟩
    intro z
    simp only [w, mul_assoc]
    exact t.cutoff.2.2 _
  have he : (∫ z, w z • U z ∂t.μ) = ∫ z, t.w z • U z ∂t.μ := by
    refine ext_inner_left ℂ fun u => ?_
    let L := innerSL ℂ u
    change L _ = L _
    have hwI : Integrable (fun z => w z • U z) t.μ :=
      (hw.1.smul hU).integrable_of_hasCompactSupport hw.2.1.smul_right
    rw [← L.integral_comp_comm hwI,
      ← L.integral_comp_comm hi]
    simp only [map_smul, smul_eq_mul]
    exact hw.independent t.μ t.cutoff (L.continuous.comp hU) (fun a z => congrArg L (hinv a z))
  change X (∫ z, t.w z • U z ∂t.μ) = (t.ω x : ℂ) • ∫ z, t.w z • U z ∂t.μ
  have hcomm (z : Z) : z * x = x * z := Subtype.ext (Subgroup.mem_center_iff.mp x.property z.val)
  rw [← X.integral_comp_comm hi, ← he, ← integral_smul]
  conv_lhs => rw [← integral_mul_left_eq_self _ x]
  apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  rw [← hcomm z, map_smul]
  unfold U w
  rw [map_smul, map_mul, Units.val_mul, Subgroup.coe_mul, mul_inv_rev]
  change t.w (z * x) • ((↑(t.ω z) * ↑(t.ω x) : ℂ) • R x.val (R (x.val⁻¹ * z.val⁻¹) y)) = _
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  simp only [smul_smul]
  congr 1
  ring

variable [LocallyCompactSpace G] [SecondCountableTopology G] (dg : Measure G) [dg.IsHaarMeasure]

include hb hc in
/-- The operator of the cutoff test factors through central averaging. -/
theorem integral_eq_cutVector (y : E) :
    (∫ g, t.cut g • R g y ∂dg) = t.cutVector R (∫ g, t.f g • R g y ∂dg) := by
  let := t.finite
  let I := fun (g : G) (z : Z) => (t.w z * (t.f (z.val * g) * (t.ω z : ℂ))) • R g y
  have hI : Continuous (Function.uncurry I) :=
    ((t.cutoff.1.comp continuous_snd).mul
      ((t.continuous.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)).mul
      (Units.continuous_val.comp (t.continuous_char.comp continuous_snd)))).smul ((hc y).comp continuous_fst)
  have hs : HasCompactSupport (Function.uncurry I) := by
    have hw := t.cutoff.2.1.isCompact
    apply HasCompactSupport.of_support_subset_isCompact
      (((hw.image continuous_subtype_val).inv.mul t.compact.isCompact).prod hw)
    rintro ⟨g,z⟩ h
    have hz : t.w z ≠ 0 := fun h0 => h (by simp [I, h0])
    have hg : t.f (z.val * g) ≠ 0 := fun h0 => h (by simp [I, h0])
    exact ⟨⟨z.val⁻¹, inv_mem_inv.mpr ⟨z, subset_closure hz, rfl⟩, z.val * g,
      subset_closure hg, inv_mul_cancel_left _ _⟩, subset_closure hz⟩
  have hZ : IsClosed (Z : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have : SecondCountableTopology Z := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SigmaFinite t.μ := by infer_instance
  have hf := integral_integral_swap (μ := dg) (ν := t.μ) (f := I)
    (hI.integrable_of_hasCompactSupport hs)
  refine Eq.trans ?_ (hf.trans ?_)
  · apply integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    unfold I cut kpTraceCutoffAverage
    rw [integral_smul_const]
    rfl
  · unfold cutVector
    apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    let X : E →L[ℂ] E := ⟨R z.val⁻¹, hb z.val⁻¹⟩
    have hi : Integrable (fun g => t.f g • R g y) dg :=
      (t.continuous.smul (hc y)).integrable_of_hasCompactSupport t.compact.smul_right
    change _ = t.w z • ((t.ω z : ℂ) • X (∫ g, t.f g • R g y ∂dg))
    rw [← X.integral_comp_comm hi, ← integral_smul, ← integral_smul]
    conv_rhs => rw [← integral_mul_left_eq_self _ z.val]
    apply integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    rw [map_smul]
    have hx : X (R (z.val * g) y) = R g y := by
      change R z.val⁻¹ (R (z.val * g) y) = _
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_left]
    simp only [hx, I, smul_smul]
    congr 1
    ring

include hb hc hΓ in
/-- The trace comes entirely from the central character space. The compressed operator
acts there by the integral of the original test scaled by the cutoff mass. -/
theorem trace_cut [DiscreteTopology (Γ.subgroupOf Z)]
    (T : E →L[ℂ] E) (hT : ∀ y, T y = ∫ g, t.cut g • R g y ∂dg) (ht : IsTraceClass T) :
    let S := (centralCharacterSpace R t.ω 1).toSubmodule
    letI : CompleteSpace S := (t.closed_characterSpace R hb).completeSpace_coe
    ∃ B : S →L[ℂ] S, IsTraceClass B ∧ operatorTrace B = operatorTrace T ∧
      ∀ y : S, (B y : E) = (∫ z, t.w z ∂t.μ) • ∫ g, t.f g • R g (y : E) ∂dg := by
  let S := (centralCharacterSpace R t.ω 1).toSubmodule
  have : CompleteSpace S := (t.closed_characterSpace R hb).completeSpace_coe
  have hS (y : E) : T y ∈ S := by
    rw [hT, t.integral_eq_cutVector R hb hc dg]
    exact t.cutVector_mem R hb hc hΓ _
  obtain ⟨htc, he⟩ := compression_trace_of_range S T ht hS
  refine ⟨_, htc, he, fun y => ?_⟩
  have heq (z : Z) (g : G) : R (z.val * g) y = (t.ω z : ℂ) • R g y := by
    rw [← Subgroup.mem_center_iff.mp z.property g, map_mul, Module.End.mul_apply,
      (mem_centralCharacterSpace_one R t.ω y).mp y.property z, map_smul]
  have hv := t.integral_cut_smul dg (hc y) heq
  rw [t.cutScalar_self] at hv
  refine Eq.trans ?_ ((hT y).trans hv)
  exact congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := S) ⟨T y, hS y⟩)

end Langlands.KazhdanPatterson.KPTraceCentralTest
