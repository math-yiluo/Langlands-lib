import Langlands.Representation.MatrixCoefficient.ModuloCenter
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.Algebra.Group.Neighborhood

/-! # Separated samples of square-integrable coefficients modulo the center -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Filter
open scoped _root_.Topology ENNReal

/-- A square-integrable representation has uniformly bounded square sums of
matrix coefficients on any family separated modulo the center. -/
def KPCentralSquareSamplesStatement : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure],
    IsSquareIntegrableModCenter ρ μ → ∀ (ℓ : SmoothDual ρ) (v : V) (U : Set G), U ∈ 𝓝 1 →
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (ι : Type) [Fintype ι] (g : ι → G),
      (∀ i j x, x ∈ U → x⁻¹ * ((g i)⁻¹ * g j) ∈ Subgroup.center G → i = j) →
      ∑ i, ‖ℓ.val (ρ (g i) v)‖ₑ ^ 2 ≤ B

theorem kpCentralSquareSamples : KPCentralSquareSamplesStatement := by
  intro G _ _ _ _ _ V _ _ ρ μ _ hs ℓ v U hU
  obtain ⟨hadm,c,hc⟩ := hs
  let Q := G ⧸ Subgroup.center G
  let q := QuotientGroup.mk' (Subgroup.center G)
  let f : Q → ℝ≥0∞ := fun z => ‖c.coefficientNorm ℓ v z‖ₑ ^ 2
  have hf : (∫⁻ z, f z ∂μ) ≠ ∞ := by
    have he := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by simp)
      (hc ℓ v).eLpNorm_lt_top
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at he
    exact he.ne
  obtain ⟨K,hK⟩ := hadm.1 v
  obtain ⟨W,hW,hw⟩ := exists_nhds_split_inv hU
  obtain ⟨T,hT,ho,h1⟩ := mem_nhds_iff.mp (inter_mem hW (K.isOpen.mem_nhds K.one_mem))
  have hopen : IsOpen (q '' T) := QuotientGroup.isOpenMap_coe _ ho
  have hp : μ (q '' T) ≠ 0 := (hopen.measure_pos μ ⟨_,1,h1,rfl⟩).ne'
  refine ⟨(∫⁻ z, f z ∂μ) / μ (q '' T), ENNReal.div_ne_top hf hp, fun ι _ g hg => ?_⟩
  let S (i : ι) := (fun z => (q (g i))⁻¹ * z) ⁻¹' (q '' T)
  have hm (i : ι) : MeasurableSet (S i) :=
    (hopen.preimage (continuous_const.mul continuous_id)).measurableSet
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) S := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    rintro z ⟨a,ha,hea⟩ ⟨b,hb,heb⟩
    apply hij
    refine hg i j (a/b) (hw a (hT ha).1 b (hT hb).1) ?_
    apply QuotientGroup.eq.mp
    change q (a/b) = q ((g i)⁻¹ * g j)
    rw [div_eq_mul_inv, map_mul, map_inv, hea, heb, map_mul, map_inv]
    group
  have he (i : ι) : (∫⁻ z in S i, f z ∂μ) = ‖ℓ.val (ρ (g i) v)‖ₑ ^ 2 * μ (q '' T) := by
    have heq : Set.EqOn f (fun _ => ‖ℓ.val (ρ (g i) v)‖ₑ ^ 2) (S i) := by
      rintro z ⟨a,ha,he⟩
      have hz : z = q (g i * a) := by rw [map_mul, he, mul_inv_cancel_left]
      rw [hz]
      change ‖‖ℓ.val (ρ (g i * a) v)‖‖ₑ ^ 2 = _
      rw [map_mul, Module.End.mul_apply, show ρ a v = v from hK ⟨_,(hT ha).2⟩, enorm_norm]
    rw [setLIntegral_congr_fun (hm i) heq, setLIntegral_const]
    unfold S
    rw [measure_preimage_mul]
  rw [ENNReal.le_div_iff_mul_le (.inl hp) (.inr hf), Finset.sum_mul]
  simp_rw [← he]
  rw [← lintegral_biUnion_finset hd (fun i _ => hm i)]
  exact setLIntegral_le_lintegral _ _

end Langlands.KazhdanPatterson
