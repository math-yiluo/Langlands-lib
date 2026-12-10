import Langlands.Representation.Archimedean.CompactOrbitSmoothness
import Langlands.Representation.Archimedean.CompactRepresentativeDensity
import Mathlib.RingTheory.Finiteness.Bilinear

/-!
# Compact-finite equivariant sections from Haar averaging

A scalar representative function on a compact group can be averaged against one
orbit of an inducing action. An average nonzero at the identity follows from a
continuous cutoff and uniform density of representative functions.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace Langlands.Archimedean

open CompactRepresentativeWeights Langlands.FiniteVectors

section Multiplication

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [AddCommGroup V] [Module ℂ V]

private def pointwiseSmul : C(K, ℂ) →ₗ[ℂ] (K → V) →ₗ[ℂ] K → V where
  toFun b :=
    { toFun := fun s k => b k • s k
      map_add' := fun s t => funext fun k => smul_add (b k) (s k) (t k)
      map_smul' := fun c s => funext fun k => smul_comm (b k) c (s k) }
  map_add' b c := LinearMap.ext fun s => funext fun k => add_smul (b k) (c k) (s k)
  map_smul' c b := LinearMap.ext fun s => funext fun k => mul_smul c (b k) (s k)

/-- Multiplication by a power of a scalar compact-finite weight preserves finite
left-translation span for vector-valued sections. -/
theorem finiteDimensional_translates_pow_smul {b : C(K, ℂ)} (hb : b ∈ finiteWeights) (n : ℕ)
    {s : K → V} (hs : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun g : K => fun k => s (g⁻¹ * k)))) :
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun g : K => fun k => (b (g⁻¹ * k)) ^ n • s (g⁻¹ * k))) := by
  let B := orbitSpan leftRegular (b ^ n)
  let S := Submodule.span ℂ (Set.range fun g : K => fun k => s (g⁻¹ * k))
  have hB : B.FG := Module.Finite.iff_fg.mp ((mem_finiteWeights _).mp (pow_mem hb n))
  letI : FiniteDimensional ℂ (Submodule.map₂ pointwiseSmul B S) :=
    (Submodule.fg_iff_finiteDimensional _).mp (hB.map₂ _ (Module.Finite.iff_fg.mp hs))
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.map₂ pointwiseSmul B S)
  apply Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  exact Submodule.apply_mem_map₂ pointwiseSmul (action_mem_orbitSpan leftRegular g (b ^ n))
    (Submodule.subset_span (Set.mem_range_self g))

end Multiplication

variable {K M V : Type*}
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (i : M →* K) (hi : Continuous i) (ν : Measure M) [ν.IsHaarMeasure]
  (σ : M →* (V →L[ℂ] V)) (hσ : IsContinuousRepresentation σ) (w : V)

include hi hσ

omit [CompactSpace K] [T2Space K] [IsTopologicalGroup M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [CompleteSpace V] in
private theorem continuous_averageIntegrand (b : C(K, ℂ)) :
    Continuous (fun z : K × M => b (z.1 * i z.2) • σ z.2 w) :=
  (b.continuous.comp (continuous_fst.mul (hi.comp continuous_snd))).smul
    (hσ.comp (continuous_snd.prodMk continuous_const))

omit [CompactSpace K] [T2Space K] [IsTopologicalGroup M] [T2Space M] [CompleteSpace V] in
private theorem integrable_averageIntegrand (b : C(K, ℂ)) (k : K) :
    Integrable (fun m => b (k * i m) • σ m w) ν :=
  ((continuous_averageIntegrand i hi σ hσ w b).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private noncomputable def covariantAverage : C(K, ℂ) →ₗ[ℂ] (K → V) where
  toFun b k := ∫ m, b (k * i m) • σ m w ∂ν
  map_add' b c := by
    funext k
    change (∫ m, (b (k * i m) + c (k * i m)) • σ m w ∂ν) = _
    simp only [add_smul]
    exact integral_add (integrable_averageIntegrand i hi ν σ hσ w b k)
      (integrable_averageIntegrand i hi ν σ hσ w c k)
  map_smul' a b := by
    funext k
    change (∫ m, (a * b (k * i m)) • σ m w ∂ν) = a • ∫ m, b (k * i m) • σ m w ∂ν
    simp only [mul_smul, integral_smul]

local notation "A" => covariantAverage i hi ν σ hσ w

omit [CompactSpace K] [T2Space K] [IsTopologicalGroup M] [T2Space M] [CompleteSpace V] in
private theorem continuous_covariantAverage (b : C(K, ℂ)) :
    Continuous (A b) := by
  let a : C(K × M, V) := ⟨_, continuous_averageIntegrand i hi σ hσ w b⟩
  exact (compactBochnerIntegral ν).continuous.comp a.curry.continuous

omit [T2Space K] [IsTopologicalGroup M] [T2Space M] [CompleteSpace V] in
private theorem continuous_covariantAverage_one :
    Continuous (fun b : C(K, ℂ) => A b 1) := by
  let a : C(C(K, ℂ) × M, V) := ⟨fun z => z.1 (i z.2) • σ z.2 w,
    (continuous_eval.comp (continuous_fst.prodMk (hi.comp continuous_snd))).smul
      (hσ.comp (continuous_snd.prodMk continuous_const))⟩
  change Continuous (fun b : C(K, ℂ) => ∫ m, b (1 * i m) • σ m w ∂ν)
  simp only [one_mul]
  exact (compactBochnerIntegral ν).continuous.comp a.curry.continuous

omit [CompactSpace K] [T2Space K] [T2Space M] in
private theorem covariantAverage_mul (b : C(K, ℂ)) (k : K) (m₀ : M) :
    A b (k * i m₀) = σ m₀⁻¹ (A b k) := by
  change (∫ m, b ((k * i m₀) * i m) • σ m w ∂ν) =
    σ m₀⁻¹ (∫ m, b (k * i m) • σ m w ∂ν)
  have hf : Integrable (fun m => b (k * i (m₀ * m)) • σ (m₀ * m) w) ν :=
    (measurePreserving_mul_left ν m₀).integrable_comp_of_integrable
      (integrable_averageIntegrand i hi ν σ hσ w b k)
  rw [← integral_mul_left_eq_self (fun m => b (k * i m) • σ m w) m₀,
    ← (σ m₀⁻¹).integral_comp_comm hf]
  apply integral_congr_ae
  filter_upwards with m
  simp only [map_mul, mul_assoc, map_smul, mul_apply_eq_comp]
  rw [← mul_apply_eq_comp (σ m₀⁻¹) (σ m₀), ← map_mul σ, inv_mul_cancel, map_one,
    one_apply_eq_self]

omit [CompactSpace K] [T2Space K] [IsTopologicalGroup M] [T2Space M] [CompleteSpace V] in
private theorem finiteDimensional_translates_covariantAverage (b : C(K, ℂ))
    (hb : IsFiniteVector leftRegular b) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g : K => fun k => A b (g⁻¹ * k))) := by
  have hmap : (orbitSpan leftRegular b).map A =
      Submodule.span ℂ (Set.range fun g : K => fun k => A b (g⁻¹ * k)) := by
    rw [orbitSpan, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext g k
    change (∫ m, b (g⁻¹ * (k * i m)) • σ m w ∂ν) =
      ∫ m, b ((g⁻¹ * k) * i m) • σ m w ∂ν
    simp only [mul_assoc]
  rw [← hmap]
  let : FiniteDimensional ℂ (orbitSpan leftRegular b) := hb
  infer_instance

omit [IsTopologicalGroup M] [T2Space M] in
private theorem exists_covariantAverage_one_ne_zero (hi' : Function.Injective i) (hw : w ≠ 0) :
    ∃ b : C(K, ℂ), A b 1 ≠ 0 := by
  let bad : Set M := {m | (⟪w, σ m w⟫_ℂ).re ≤ 0}
  have hc : Continuous (fun m => (⟪w, σ m w⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner
      (hσ.comp (continuous_id.prodMk continuous_const)))
  have hone : 0 < (⟪w, σ 1 w⟫_ℂ).re := by
    rw [map_one, one_apply_eq_self]
    exact (re_inner_self_pos (𝕜 := ℂ)).mpr hw
  have hb : IsClosed (i '' bad) :=
    (((isClosed_le hc continuous_const).isCompact : IsCompact bad).image hi).isClosed
  have hd : Disjoint (i '' bad) ({1} : Set K) := by
    refine Set.disjoint_left.mpr ?_
    rintro k ⟨m, hm, rfl⟩ hk
    have hm₁ : m = 1 := hi' ((Set.mem_singleton_iff.mp hk).trans (map_one i).symm)
    subst m
    exact (not_le_of_gt hone) hm
  obtain ⟨r, hr₀, hr₁, hr⟩ := exists_continuous_zero_one_of_isClosed hb isClosed_singleton hd
  let b : C(K, ℂ) := ⟨fun k => (r k : ℂ), Complex.continuous_ofReal.comp r.continuous⟩
  refine ⟨b, ?_⟩
  let ℓ : V →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ w).restrictScalars ℝ)
  let q : M → ℝ := fun m => r (i m) * (⟪w, σ m w⟫_ℂ).re
  have hq : Continuous q := (r.continuous.comp hi).mul hc
  have hqint : Integrable q ν :=
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq₀ : 0 ≤ q := by
    intro m
    by_cases hm : m ∈ bad
    · have hzero : r (i m) = 0 := hr₀ ⟨m, hm, rfl⟩
      simp [q, hzero]
    · exact mul_nonneg (hr _).1 (le_of_not_ge hm)
  have hq₁ : 0 < q 1 := by
    have h₁ : r 1 = 1 := hr₁ (Set.mem_singleton _)
    simpa only [q, map_one i, h₁, one_mul] using hone
  have hpos := integral_pos_of_integrable_nonneg_nonzero hq hqint hq₀ hq₁.ne'
  have heq : ℓ (A b 1) = ∫ m, q m ∂ν := by
    change ℓ (∫ m, b (1 * i m) • σ m w ∂ν) = _
    rw [← ℓ.integral_comp_comm (integrable_averageIntegrand i hi ν σ hσ w b 1)]
    congr 1
    funext m
    change ((⟪w, (r (1 * i m) : ℂ) • σ m w⟫_ℂ).re) =
      r (i m) * (⟪w, σ m w⟫_ℂ).re
    rw [inner_smul_right, Complex.mul_re]
    simp
  intro hzero
  rw [hzero, map_zero] at heq
  exact hpos.ne' heq.symm

variable [MeasurableSpace K] [BorelSpace K]

omit [T2Space M] in
include ν in
/-- A compact subgroup acting continuously on a complex Hilbert space admits
a covariant continuous section with finite left-translation span and nonzero
value at the identity. -/
theorem exists_compactFiniteCovariantSection (μ : Measure K) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] (hi' : Function.Injective i) (hw : w ≠ 0) :
    ∃ s : K → V, Continuous s ∧ s 1 ≠ 0 ∧
      (∀ k m, s (k * i m) = σ m⁻¹ (s k)) ∧
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g : K => fun k => s (g⁻¹ * k))) := by
  obtain ⟨b, hb⟩ := exists_covariantAverage_one_ne_zero i hi ν σ hσ w hi' hw
  have hOpen : IsOpen {b : C(K, ℂ) | A b 1 ≠ 0} :=
    (isClosed_eq (continuous_covariantAverage_one i hi ν σ hσ w) continuous_const).isOpen_compl
  obtain ⟨c, hc, hne⟩ := (dense_finiteWeights_of_haar μ).exists_mem_open hOpen ⟨b, hb⟩
  exact ⟨A c, continuous_covariantAverage i hi ν σ hσ w c, hne,
    covariantAverage_mul i hi ν σ hσ w c, finiteDimensional_translates_covariantAverage
      i hi ν σ hσ w c hc⟩

end Langlands.Archimedean
