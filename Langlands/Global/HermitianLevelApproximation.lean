import Langlands.Global.HermitianPhaseSummability

/-! # Recovering the Hermitian phase series by level approximation -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField Filter Topology Set
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
open Langlands.Automorphic.CuspidalWhittaker

variable {r d : ℕ}
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowQuotient ℚ r) := borel _
private local instance : BorelSpace (RowQuotient ℚ r) := ⟨rfl⟩
private local instance : T2Space (RowQuotient ℚ r) :=
  inferInstanceAs (T2Space (Fin 1 → Fin r → AdeleQuotient ℚ))
private local instance : MeasurableSpace (RowVector ℚ r) := borel _
private local instance : BorelSpace (RowVector ℚ r) := ⟨rfl⟩

local notation "ρ" => rectangleMeasure ℚ 1 r
local notation "ν" => matrixQuotientHaar ℚ 1 r

/-- Compactly supported continuous tests are admissible for row periodization. -/
theorem rowDominated_of_compact {k : RowVector ℚ r → ℂ} (hc : Continuous k)
    (hk : HasCompactSupport k) : IsRowDominated ℚ r k := by
  have hK := hk.isCompact.image (continuous_finiteCoordinates ℚ r)
  have hK' : IsCompact (⋃ j : Fin r, (fun a : FinRow ℚ r => a j) ''
      (finiteCoordinates ℚ r '' tsupport k)) :=
    isCompact_iUnion fun j => hK.image (continuous_apply j)
  obtain ⟨d₀, hd, hdK⟩ := exists_integer_mul_mem_of_isCompact ℚ hK'
  refine ⟨d₀, hd, fun x hx j => hdK _ (Set.mem_iUnion.mpr
    ⟨j, _, ⟨x, subset_tsupport _ hx, rfl⟩, rfl⟩), fun N => ?_⟩
  have h := (continuous_const.add (continuous_archimedeanCoordinates ℚ r).norm :
    Continuous fun x => 1 + ‖archimedeanCoordinates ℚ r x‖).pow N
  obtain ⟨C, hC⟩ := (h.mul hc.norm).bounded_above_of_compact_support (hk.norm.mul_left)
  exact ⟨C, fun x => le_trans (le_abs_self _) (hC x)⟩

/-- Unfolding a continuous weight on the quotient against a compact kernel. -/
theorem integral_weighted_periodization (D : C(RowQuotient ℚ r, ℂ))
    (k : RowVector ℚ r → ℂ) (hc : Continuous k) (hk : HasCompactSupport k) :
    (∫ y, D y * quotientPeriodization ℚ r k hc (rowDominated_of_compact hc hk) y ∂ν) =
      ∫ v, D (matrixQuotientMap v) * k v ∂ρ := by
  let g := quotientPeriodization ℚ r k hc (rowDominated_of_compact hc hk)
  have hi : Integrable (fun v => D (matrixQuotientMap v) * k v) ρ :=
    ((D.continuous.comp (continuous_matrixQuotientMap ℚ r)).mul hc).integrable_of_hasCompactSupport
      hk.mul_left
  symm
  refine integral_eq_integral_periodization ℚ r _ hi (fun y => D y * g y) ?_
    (D.continuous.mul g.continuous).aestronglyMeasurable
  intro v
  unfold g
  rw [quotientPeriodization_mk, ← (ratRowEquiv ℚ r).hasSum_iff]
  refine ((summable_periodization ℚ r (rowDominated_of_compact hc hk) v).hasSum.mul_left
    (D (matrixQuotientMap v))).congr_fun fun C => ?_
  change D (matrixQuotientMap (ratRow ℚ r C + v)) * k (ratRow ℚ r C + v) = _
  rw [matrixQuotientMap_ratRow_add]

variable {ι : Type*}

/-- A normalized family in the adelic level coordinates concentrating at zero. -/
def IsLevelApproximation (l : Filter ι) (k : ι → RowVector ℚ r → ℂ) : Prop :=
  (∀ i, Continuous (k i) ∧ HasCompactSupport (k i) ∧
    (∫ v, k i v ∂ρ) = 1 ∧ (∫ v, ‖k i v‖ ∂ρ) = 1) ∧
  ∀ s ∈ 𝓝 (0 : RowVector ℚ r), ∀ᶠ i in l, Function.support (k i) ⊆ s

abbrev LevelNeighborhood (r : ℕ) := {s : Set (RowVector ℚ r) // s ∈ 𝓝 0}

theorem levelNeighborhood_neBot (r : ℕ) : (atBot : Filter (LevelNeighborhood r)).NeBot := by
  let : Nonempty (LevelNeighborhood r) := ⟨⟨univ, univ_mem⟩⟩
  let : IsCodirectedOrder (LevelNeighborhood r) :=
    ⟨fun s t => ⟨⟨s.val ∩ t.val, inter_mem s.property t.property⟩, inter_subset_left,
      inter_subset_right⟩⟩
  infer_instance

/-- Normalize a nonnegative continuous cutoff inside each neighborhood. -/
theorem exists_levelApproximation :
    ∃ k : LevelNeighborhood r → RowVector ℚ r → ℂ, IsLevelApproximation atBot k := by
  let : LocallyCompactSpace (Adeles ℚ) := adeles_locallyCompactSpace ℚ
  let : T2Space (Adeles ℚ) := t2Space_adeles ℚ
  let : LocallyCompactSpace (RowVector ℚ r) :=
    inferInstanceAs (LocallyCompactSpace (Fin 1 → Fin r → Adeles ℚ))
  let : T2Space (RowVector ℚ r) := inferInstanceAs (T2Space (Fin 1 → Fin r → Adeles ℚ))
  have hex (s : LevelNeighborhood r) : ∃ k : RowVector ℚ r → ℂ,
      (Continuous k ∧ HasCompactSupport k ∧ (∫ v, k v ∂ρ) = 1 ∧ (∫ v, ‖k v‖ ∂ρ) = 1) ∧
      Function.support k ⊆ s.val := by
    have hd : Disjoint ({0} : Set (RowVector ℚ r)) (interior s.val)ᶜ :=
      disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr s.property))
    obtain ⟨f, hf, hz, hc, hn⟩ := exists_continuous_one_zero_of_isCompact
      isCompact_singleton isOpen_interior.isClosed_compl hd
    let m := ∫ v, f v ∂ρ
    have hm : 0 < m := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc
      (fun x => (hn x).1) (show f 0 ≠ 0 by rw [hf (mem_singleton _)]; exact one_ne_zero)
    have hi : (∫ v, f v * m⁻¹ ∂ρ) = 1 := by rw [integral_mul_const]; exact mul_inv_cancel₀ hm.ne'
    refine ⟨fun v => ((f v * m⁻¹ : ℝ) : ℂ), ⟨by fun_prop, ?_, ?_, ?_⟩, ?_⟩
    · exact hc.comp_left (g := fun a => ((a * m⁻¹ : ℝ) : ℂ)) (by simp)
    · rw [integral_complex_ofReal, hi, Complex.ofReal_one]
    · simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (hn _).1 (inv_nonneg.mpr hm.le))] using hi
    · intro v hv
      by_contra h
      have hzero : f v = 0 := hz (fun hv' => h (interior_subset hv'))
      exact hv (by simp [hzero])
  choose k hk using hex
  refine ⟨k, fun i => (hk i).1, fun s hs => ?_⟩
  filter_upwards [eventually_le_atBot (⟨s, hs⟩ : LevelNeighborhood r)] with i hi
  exact (hk i).2.trans hi

theorem IsLevelApproximation.tendsto {l : Filter ι} {k : ι → RowVector ℚ r → ℂ}
    (hk : IsLevelApproximation l k) (D : C(RowQuotient ℚ r, ℂ)) :
    Tendsto (fun i => ∫ v, D (matrixQuotientMap v) * k i v ∂ρ) l
      (𝓝 (D (matrixQuotientMap 0))) := by
  have hc := D.continuous.comp (continuous_matrixQuotientMap ℚ r)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₀ := hc.continuousAt (x := 0)
  filter_upwards [hk.2 _ (Metric.tendsto_nhds.mp h₀ (ε / 2) (half_pos hε))] with i hi
  obtain ⟨hci, hki, h1, h2⟩ := hk.1 i
  have hki' := hci.integrable_of_hasCompactSupport (μ := ρ) hki
  have hdi : Integrable (fun v => D (matrixQuotientMap v) * k i v) ρ := (hc.mul hci).integrable_of_hasCompactSupport (μ := ρ) hki.mul_left
  let c := D (matrixQuotientMap 0)
  have he : c = ∫ v, c * k i v ∂ρ := by rw [integral_const_mul, h1, mul_one]
  change dist (∫ v, D (matrixQuotientMap v) * k i v ∂ρ) c < ε
  rw [dist_eq_norm, he, ← integral_sub hdi (hki'.const_mul c)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hki'.norm.const_mul (ε / 2)) ?_) ?_
  · exact ae_of_all _ fun v => by
      rw [← sub_mul, norm_mul]
      by_cases hv : k i v = 0
      · simp [hv]
      · have hb : dist (D (matrixQuotientMap v)) c < ε / 2 := hi hv
        rw [dist_eq_norm] at hb
        exact mul_le_mul_of_nonneg_right hb.le (norm_nonneg _)
  · rw [integral_const_mul, h2, mul_one]
    exact half_lt_self hε

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ) (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))
local notation "μ" => frameHaar b
local notation "Q" => adelicFramePhase σ a
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩

/-- The level kernel integral is taken before passage to the quotient. -/
def frameKernelIntegral (f : Z → ℂ) (k : RowVector ℚ r → ℂ) : ℂ :=
  ∫ x, f x * periodization ℚ r k (frameLevelRow σ c a x) ∂μ

omit [Module.Finite ℚ B] in
theorem frameKernelIntegral_eq_of_density (f : Z → ℂ) (D : C(RowQuotient ℚ r, ℂ))
    (hD : IsFrameLevelDensity σ a c b f D) (k : RowVector ℚ r → ℂ)
    (hc : Continuous k) (hk : HasCompactSupport k) :
    frameKernelIntegral σ a c b f k = ∫ v, D (matrixQuotientMap v) * k v ∂ρ := by
  rw [← integral_weighted_periodization D k hc hk, hD]
  unfold frameKernelIntegral frameLevelClass
  simp_rw [quotientPeriodization_mk]

/-- Approximation in the full level space recovers the phase series with
no summability hypothesis on its coefficients. -/
theorem tendsto_frameKernelIntegral [IsSimpleRing B] (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind)
    (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) (f : Z → ℂ) (hc : Continuous f)
    (hf : IsFrameBoxDominated f) (hc' : Continuous (phaseFourier μ (adelicFramePairing σ a) f))
    (hf' : IsFrameBoxDominated (phaseFourier μ (adelicFramePairing σ a) f))
    {l : Filter ι} {k : ι → RowVector ℚ r → ℂ} (hk : IsLevelApproximation l k) :
    Tendsto (fun i => frameKernelIntegral σ a c b f (k i)) l (𝓝 (phaseIntegralSeries μ Q f)) := by
  obtain ⟨D, hD, he⟩ := exists_frameLevelDensity_of_box b σ a c ha hσ hdiv f hc hf hc' hf'
  rw [← he]
  exact (hk.tendsto D).congr' (Eventually.of_forall fun i =>
    (frameKernelIntegral_eq_of_density σ a c b f D hD _ (hk.1 i).1 (hk.1 i).2.1).symm)

end Langlands.Global.WeilSiegel
