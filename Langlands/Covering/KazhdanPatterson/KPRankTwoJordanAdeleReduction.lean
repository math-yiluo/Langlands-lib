import Langlands.Automorphic.RankOneDeterminantBand
import Langlands.Global.AdelicUnipotentStrongApproximation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.NormOneIdeleClass
open Filter Set
open scoped _root_.Topology NNReal

variable (F : Type) [Field F] [NumberField F]
local notation "A" => Adeles F
local notation "d" => Global.diagonal F
local notation "v" => IdeleAbsoluteValue.full F

/-- Extension of the positive norm section to zero in the adèle ring.
At zero only the finite components remain. -/
def jordanContraction (r : ℝ≥0) : A :=
  (PositiveRealIdeles.infiniteRealEmbedding F ((r ^ (Module.finrank ℚ F : ℝ)⁻¹ : ℝ≥0) : ℝ), 1)

theorem continuous_jordanContraction : Continuous (jordanContraction F) :=
  ((PositiveRealIdeles.continuous_infiniteRealEmbedding F).comp
    (NNReal.continuous_coe.comp (NNReal.continuous_rpow_const (inv_nonneg.mpr
      (Nat.cast_nonneg (Module.finrank ℚ F)))))).prodMk continuous_const

theorem jordanContraction_unit (r : ℝ≥0ˣ) :
    jordanContraction F r.val = (IdeleAbsoluteValue.normSection F r).val := rfl

theorem jordanContraction_zero : jordanContraction F 0 = (0,1) := by
  have hd : 0 < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  simp [jordanContraction,NNReal.zero_rpow (inv_pos.mpr hd).ne']

private theorem move_finite {U : Set A} (hU : U ∈ 𝓝 0) (u : Ideles F) (x : A) :
    ∃ q : F, jordanContraction F 0 * u.val * (d q + x) ∈ U := by
  let g : FiniteAdeles F → A := fun y => (0,y+x.2)
  have hg : Continuous g := continuous_const.prodMk (continuous_id.add continuous_const)
  let f : FiniteAdeles F → A := fun y => u.val * g y
  have hf : Continuous f := continuous_const.mul hg
  have hzero : f (-x.2) = 0 := by
    have h : g (-x.2) = 0 := Prod.ext rfl (neg_add_cancel _)
    exact (congrArg (u.val * ·) h).trans (mul_zero _)
  have hV : f ⁻¹' U ∈ 𝓝 (-x.2) := hf.continuousAt.preimage_mem_nhds (hzero.symm ▸ hU)
  obtain ⟨_,hy,q,rfl⟩ := mem_closure_iff_nhds.mp (denseRange_finiteAdeles_algebraMap F (-x.2)) _ hV
  refine ⟨q,?_⟩
  rw [mul_comm _ u.val,mul_assoc]
  have he : jordanContraction F 0 * (d q + x) = g (algebraMap F (FiniteAdeles F) q) := by
    rw [jordanContraction_zero]
    exact Prod.ext (zero_mul (d q + x).1) (one_mul (d q + x).2)
  rw [he]
  exact hy

private theorem move_on_compact {U : Set A} (hU : U ∈ 𝓝 0)
    {C : Set (Ideles F)} (hC : IsCompact C) {D : Set A} (hD : IsCompact D) :
    ∀ᶠ r : ℝ≥0 in 𝓝 0, ∀ p ∈ C ×ˢ D, ∃ q : F,
      jordanContraction F r * p.1.val * (d q + p.2) ∈ U := by
  obtain ⟨V,hVU,hV,h0⟩ := mem_nhds_iff.mp hU
  apply (hC.prod hD).eventually_forall_of_forall_eventually
  intro p _
  obtain ⟨q,hq⟩ := move_finite F (hV.mem_nhds h0) p.1 p.2
  let f : ℝ≥0 × Ideles F × A → A := fun y =>
    jordanContraction F y.1 * y.2.1.val * (d q + y.2.2)
  have hf : Continuous f := (((continuous_jordanContraction F).comp continuous_fst).mul
    (Units.continuous_val.comp (continuous_fst.comp continuous_snd))).mul
      (continuous_const.add (continuous_snd.comp continuous_snd))
  have hm : f ⁻¹' V ∈ 𝓝 (0,p) := hf.continuousAt.preimage_mem_nhds (hV.mem_nhds hq)
  exact eventually_of_mem hm fun y hy => ⟨q,hVU hy⟩

/-- For every sufficiently small idèle norm, every additive coset has a representative
which the idèle carries into the prescribed neighborhood of zero. -/
theorem eventually_small_adele_representatives {U : Set A} (hU : U ∈ 𝓝 0) :
    ∀ᶠ t : Ideles F in comap (fun t => (v t : ℝ≥0)) (𝓝 0),
      ∀ x : A, ∃ q : F, t.val * (d q + x) ∈ U := by
  obtain ⟨C,hC,_,hcover⟩ := exists_isCompact_fundamentalSet F
  obtain ⟨D,hD,hadd⟩ := exists_isCompact_algebraMap_add_mem F
  filter_upwards [tendsto_comap.eventually (move_on_compact F hU hC hD)] with t ht x
  let s := IdeleAbsoluteValue.normSection F (v t)
  have hnorm : s⁻¹ * t ∈ normOneIdeles F := by
    change v (s⁻¹ * t) = 1
    rw [map_mul,map_inv,show v s = v t from IdeleAbsoluteValue.full_normSection F _,inv_mul_cancel]
  obtain ⟨a,ha⟩ := hcover _ hnorm
  let b := diagonalUnits F a
  obtain ⟨f,hf⟩ := hadd ((b⁻¹).val * x)
  obtain ⟨q,hq⟩ := ht (b * (s⁻¹ * t), d f + (b⁻¹).val * x) ⟨ha,hf⟩
  have he : s * (b * (s⁻¹ * t)) = t * b := by rw [mul_left_comm,mul_inv_cancel_left,mul_comm]
  refine ⟨a.val * (q + f),?_⟩
  change jordanContraction F (v t).val * (b * (s⁻¹ * t)).val * (d q + (d f + (b⁻¹).val * x)) ∈ U at hq
  rw [jordanContraction_unit,← Units.val_mul,he,Units.val_mul,mul_assoc,← add_assoc,
    mul_add,← mul_assoc,Units.mul_inv,one_mul] at hq
  rw [map_mul,map_add]
  exact hq

end Langlands.KazhdanPatterson.RankTwoMoments
