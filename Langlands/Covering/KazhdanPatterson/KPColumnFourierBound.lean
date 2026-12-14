import Langlands.HarmonicAnalysis.Bicharacter.Instances

/-! # Simultaneous bounds on families of column Fourier transforms -/

noncomputable section

namespace Langlands.KazhdanPatterson.MirabolicRank

open MeasureTheory HarmonicAnalysis Filter
open scoped ENNReal Topology

/-- On a compact set of positive measure, some point bounds all finite sums at once.
The summands are locally constant and the sums have a common integral bound. -/
theorem exists_point_of_sum_bound {X ι : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (U : Set X) (hU : IsCompact U) (hp : μ U ≠ 0) (ht : μ U ≠ ∞)
    (f : ι → X → ℝ≥0∞) (hf : ∀ i, IsLocallyConstant (f i))
    (B : ℝ≥0∞) (hB : B ≠ ∞) (hb : ∀ s : Finset ι, (∫⁻ y, ∑ i ∈ s, f i y ∂μ) ≤ B) :
    ∃ y ∈ U, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s : Finset ι, ∑ i ∈ s, f i y ≤ C := by
  classical
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hB hp)
  let A (s : Finset ι) := {y | (k : ℝ≥0∞) < ∑ i ∈ s, f i y}
  have ho (s) : IsOpen (A s) := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have he : ∀ᶠ z in 𝓝 y, ∀ i ∈ s, f i z = f i y :=
      (eventually_all_finset s).mpr fun i _ => (hf i).eventually_eq y
    filter_upwards [he] with z hz
    exact lt_of_lt_of_eq hy (Finset.sum_congr rfl hz).symm
  have hd : Directed (· ⊆ ·) A := by
    intro s t
    have hm : Monotone A := by
      intro a b hab y hy
      change (k : ℝ≥0∞) < ∑ i ∈ b, f i y
      exact lt_of_lt_of_le (show (k : ℝ≥0∞) < ∑ i ∈ a, f i y from hy)
        (Finset.sum_le_sum_of_subset_of_nonneg hab fun _ _ _ => bot_le)
    exact ⟨s ∪ t, hm Finset.subset_union_left, hm Finset.subset_union_right⟩
  by_contra! h
  have hc : U ⊆ ⋃ s, A s := by
    intro y hy
    exact Set.mem_iUnion.mpr (h y hy k (by simp))
  obtain ⟨s,hs⟩ := hU.elim_directed_cover A ho hc hd
  apply hk.not_ge
  apply (ENNReal.le_div_iff_mul_le (Or.inl hp) (Or.inl ht)).mpr
  calc
    (k : ℝ≥0∞) * μ U = ∫⁻ _ in U, (k : ℝ≥0∞) ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in U, ∑ i ∈ s, f i y ∂μ := setLIntegral_mono' hU.measurableSet fun y hy => (hs hy).le
    _ ≤ _ := (setLIntegral_le_lintegral _ _).trans (hb s)

/-- A common square-sum estimate at one frequency in a prescribed compact region,
for an arbitrary family of Schwartz–Bruhat functions on a column space. -/
def KPColumnFourierBoundStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F] (ψ : UnitaryAdditiveCharacter F) (d : ℕ)
    (μ : Measure (Fin d → F)) [μ.IsAddHaarMeasure] (U : Set (Fin d → F)),
    IsCompact U → μ U ≠ 0 → ∀ (ι : Type) (f : ι → (Fin d → F) → ℂ),
    (∀ i, f i ∈ schwartzBruhatSubmodule (Fin d → F)) →
    (∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ s : Finset ι, ∑ i ∈ s, (∫⁻ x, ‖f i x‖ₑ ^ 2 ∂μ) ≤ B) →
    ∃ y ∈ U, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s : Finset ι,
      ∑ i ∈ s, ‖∫ x, ψ.complex (y ⬝ᵥ x) * f i x ∂μ‖ₑ ^ 2 ≤ C

theorem kpColumnFourierBound : KPColumnFourierBoundStatement := by
  intro F _ _ _ _ _ _ ψ d μ _ U hU hp ι f hf hb
  obtain ⟨B,hB,hb⟩ := hb
  have := GeneralLocalField.secondCountableTopology F
  have he := isSelfDualBicharacter_rowPairing ψ d
  obtain ⟨C,hC,hinv⟩ := exists_pos_bicharacterFourier_bicharacterFourier μ he
  let g := fun i => bicharacterFourier μ (fun y x => ψ.complex (rowPairing y x)) (f i)
  have hg (i) : IsLocallyConstant (g i) := (bicharacterFourier_mem μ he (hf i)).1
  refine exists_point_of_sum_bound μ U hU hp hU.measure_lt_top.ne
    (fun i y => ‖g i y‖ₑ ^ 2) (fun i => (hg i).comp (fun z => ‖z‖ₑ ^ 2))
    (ENNReal.ofReal C * B) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB) ?_
  intro s
  rw [lintegral_finsetSum s (fun i _ => ((hg i).continuous.measurable.enorm.pow_const 2))]
  calc
    _ = ∑ i ∈ s, ENNReal.ofReal C * (∫⁻ x, ‖f i x‖ₑ ^ 2 ∂μ) :=
      Finset.sum_congr rfl fun i _ => lintegral_enorm_bicharacterFourier_sq μ he C hC hinv (hf i)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_right (hb s) _

end Langlands.KazhdanPatterson.MirabolicRank
