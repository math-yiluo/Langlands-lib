import Langlands.Analysis.CompactGroupAverage
import Langlands.Representation.Archimedean.GKModule

/-!
# Averages over a compact group: orbit-finite vectors and dense invariant images

Let `σ` be a jointly continuous representation of a compact group `K` on a complete locally
convex space `V`, and `μ` a left-invariant probability measure on `K`.

* `exists_sum_compactAverage_matrixCoeff`: an orbit-finite vector `v` is a finite sum
  `∑ᵢ ∫ (τ k⁻¹ *ᵥ a)ᵢ σ(k) bᵢ dk`, where `τ` is the continuous matrix representation of `K` on
  the span of the orbit of `v`. This is the decomposition behind
  `Langlands.Analysis.exists_sum_compactAverage_of_isOrbitFinite`, recorded without an
  admissibility hypothesis on `σ`.
* `mem_range_of_isOrbitFinite`: if `ι : W → V` is injective with dense range and intertwines a
  representation `ρ` of `K` on `W` all of whose vectors are `K`-finite and whose spaces of
  intertwiners from continuous matrix representations are finite-dimensional (an admissible
  `K`-module), then every orbit-finite vector of `V` lies in `ι(W)`. Each average
  `w ↦ ∫ (τ k⁻¹ *ᵥ a)ᵢ σ(k) w dk` maps `ι(W)` into the image under `ι` of the finite-dimensional
  space `{T a : T a K-intertwiner (Fin d → ℂ) → W}`, which is closed, so by continuity and density
  it maps all of `V` there.
* `mem_closure_compactAverage_isLeftFinite`: every vector `w` is a limit of the averages
  `∫ c(k) σ(k) w dk` against left-finite weights `c`, when the left-finite functions separate the
  points of `K`. This is the approximation behind
  `Langlands.Analysis.mem_closure_isOrbitFinite`, keeping the form of the approximants.
-/

noncomputable section

open MeasureTheory Set Topology Filter Matrix

set_option autoImplicit false

namespace Langlands.Analysis

section Average

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [UniformSpace V] [IsUniformAddGroup V] [ContinuousSMul ℂ V] [LocallyConvexSpace ℝ V]
  [T2Space V] [CompleteSpace V]
variable {σ : K →* (V →L[ℂ] V)}

/-- An orbit-finite vector `v` is a finite sum of averages `∫ (τ k⁻¹ *ᵥ a)ᵢ σ(k) bᵢ dk` for a
continuous matrix representation `τ` of `K` (that on the span of the orbit of `v`). -/
theorem exists_sum_compactAverage_matrixCoeff [IsTopologicalGroup K] [μ.IsMulLeftInvariant]
    (hσ : Continuous fun p : K × V => σ p.1 p.2) {v : V} (hv : IsOrbitFinite σ v) :
    ∃ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ) (a : Fin d → ℂ)
      (b : Fin d → V), v = ∑ i, compactAverage μ σ (matrixCoeffWeight τ hτ i a) (b i) := by
  classical
  set F := Submodule.span ℂ (Set.range fun k : K => σ k v) with hF
  have : FiniteDimensional ℂ F := hv
  have hFσ : ∀ k, ∀ x ∈ F, σ k x ∈ F := by
    intro k x hx
    have hle : F.map (σ k : V →ₗ[ℂ] V) ≤ F := by
      rw [hF, Submodule.map_span_le]
      rintro _ ⟨h, rfl⟩
      exact Submodule.subset_span ⟨k * h, by simp [map_mul]⟩
    exact hle (Submodule.mem_map_of_mem hx)
  have hv0 : v ∈ F := Submodule.subset_span ⟨1, by simp⟩
  let ρ : K →* (F →ₗ[ℂ] F) :=
    { toFun := fun k => (σ k : V →ₗ[ℂ] V).restrict (hFσ k)
      map_one' := by
        ext x
        simp
      map_mul' := fun k h => by
        ext x
        simp [map_mul] }
  let b := Module.finBasis ℂ F
  let d := Module.finrank ℂ F
  let τ : K →* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun k => LinearMap.toMatrix b b (ρ k)
      map_one' := by
        rw [map_one]
        exact LinearMap.toMatrix_one b
      map_mul' := fun k h => by
        rw [map_mul]
        exact LinearMap.toMatrix_mul b _ _ }
  have hτ : Continuous τ := by
    refine continuous_matrix fun i j => ?_
    show Continuous fun k => LinearMap.toMatrix b b (ρ k) i j
    simp only [LinearMap.toMatrix_apply]
    have h1 : Continuous fun k : K => (⟨σ k (b j : V), hFσ k _ (b j).2⟩ : F) :=
      (continuous_orbit hσ _).subtype_mk _
    exact (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp h1
  let a : Fin d → ℂ := b.repr ⟨v, hv0⟩
  have key : ∀ k, ∑ i, (τ k⁻¹ *ᵥ a) i • σ k (b i : V) = v := by
    intro k
    have h1 : τ k⁻¹ *ᵥ a = b.repr (ρ k⁻¹ ⟨v, hv0⟩) :=
      LinearMap.toMatrix_mulVec_repr b b _ _
    have h2 : ((ρ k⁻¹ ⟨v, hv0⟩ : F) : V) = σ k⁻¹ v := rfl
    rw [h1]
    calc ∑ i, (b.repr (ρ k⁻¹ ⟨v, hv0⟩)) i • σ k (b i : V)
        = σ k (Subtype.val (∑ i, (b.repr (ρ k⁻¹ ⟨v, hv0⟩)) i • b i)) := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
      _ = v := by
          have h3 : σ k (σ k⁻¹ v) = σ (k * k⁻¹) v := by
            rw [map_mul]
            rfl
          rw [b.sum_repr, h2, h3, mul_inv_cancel, map_one]
          rfl
  refine ⟨d, τ, hτ, a, fun i => (b i : V), ?_⟩
  have hsum := HasWeakIntegral.finset_sum (μ := μ) Finset.univ fun i _ =>
    hasWeakIntegral_compactAverage hσ (matrixCoeffWeight τ hτ i a) (b i : V)
  refine (hasWeakIntegral_const (μ := μ) v).unique (hsum.congr_ae ?_)
  exact Eventually.of_forall fun k => by simpa using key k

/-- **Orbit-finite vectors in a dense admissible image.** Let `ι : W → V` be injective with dense
range, intertwining a representation `ρ` of `K` on `W` whose vectors are all `K`-finite and whose
intertwiner spaces from continuous matrix representations are finite-dimensional. Then every
orbit-finite vector of `V` lies in the range of `ι`. -/
theorem mem_range_of_isOrbitFinite [IsTopologicalGroup K] [T2Space K]
    [μ.IsMulLeftInvariant]
    (hσ : Continuous fun p : K × V => σ p.1 p.2)
    {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ K W}
    (hadm : ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      FiniteDimensional ℂ (Langlands.Archimedean.gkIntertwiners ρ d τ))
    (hfin : ∀ w : W, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => ρ k w)))
    (ι : W →ₗ[ℂ] V) (hinj : Function.Injective ι) (hdense : DenseRange ι)
    (hρ : ∀ k w, σ k (ι w) = ι (ρ k w)) {x : V} (hx : IsOrbitFinite σ x) :
    x ∈ LinearMap.range ι := by
  obtain ⟨d, τ, hτ, a, c, rfl⟩ := exists_sum_compactAverage_matrixCoeff (μ := μ) hσ hx
  refine Submodule.sum_mem _ fun i _ => ?_
  have := hadm d τ hτ
  set N : Submodule ℂ V :=
    ((Langlands.Archimedean.gkIntertwiners ρ d τ).map (LinearMap.applyₗ a)).map ι with hN
  have hNc : IsClosed (N : Set V) := Submodule.closed_of_finiteDimensional _
  have hmaps : MapsTo (compactAverageCLM μ hσ (matrixCoeffWeight τ hτ i a)) (Set.range ι)
      (N : Set V) := by
    rintro _ ⟨w, rfl⟩
    set E := Submodule.span ℂ (Set.range fun k : K => ρ k w) with hE
    have : FiniteDimensional ℂ E := hfin w
    have hEρ : ∀ k, ∀ e ∈ E, ρ k e ∈ E := by
      intro k e he
      have hle : E.map (ρ k) ≤ E := by
        rw [hE, Submodule.map_span_le]
        rintro _ ⟨h, rfl⟩
        exact Submodule.subset_span ⟨k * h, by simp [map_mul]⟩
      exact hle (Submodule.mem_map_of_mem he)
    have hEc : IsClosed ((E.map ι : Submodule ℂ V) : Set V) :=
      Submodule.closed_of_finiteDimensional _
    have hEσ : ∀ k, ∀ y ∈ E.map ι, σ k y ∈ E.map ι := by
      rintro k _ ⟨e, he, rfl⟩
      exact ⟨ρ k e, hEρ k e he, (hρ k e).symm⟩
    have hw : ι w ∈ E.map ι := ⟨w, Submodule.subset_span ⟨1, by simp⟩, rfl⟩
    set T : (Fin d → ℂ) →ₗ[ℂ] V := (averageIntertwiner μ hσ τ hτ i (ι w)).1 with hT
    have hTr : ∀ y, T y ∈ LinearMap.range ι := by
      intro y
      obtain ⟨e, -, he⟩ := compactAverage_mem (μ := μ) hσ (E.map ι) hEc hEσ
        (matrixCoeffWeight τ hτ i y) hw
      exact ⟨e, he⟩
    let e := LinearEquiv.ofInjective ι hinj
    let T' : (Fin d → ℂ) →ₗ[ℂ] W := e.symm.toLinearMap ∘ₗ T.codRestrict (LinearMap.range ι) hTr
    have hT' : ∀ y, ι (T' y) = T y := by
      intro y
      have h := e.apply_symm_apply (T.codRestrict (LinearMap.range ι) hTr y)
      exact congrArg Subtype.val h
    have hT'mem : T' ∈ Langlands.Archimedean.gkIntertwiners ρ d τ := by
      show ∀ (k : K) (x : Fin d → ℂ), T' (τ k *ᵥ x) = ρ k (T' x)
      intro k y
      apply hinj
      rw [hT', ← hρ, hT']
      exact (averageIntertwiner μ hσ τ hτ i (ι w)).2 k y
    refine ⟨T' a, ⟨T', hT'mem, rfl⟩, ?_⟩
    rw [hT']
    rfl
  have hb : c i ∈ closure (Set.range ι) := by
    rw [hdense.closure_range]
    trivial
  have h := map_mem_closure (compactAverageCLM μ hσ _).continuous hb hmaps
  rw [hNc.closure_eq] at h
  obtain ⟨y, -, hy⟩ := h
  exact ⟨y, hy⟩

/-- **Approximation by averages against left-finite weights.** If the left-finite functions
separate the points of `K`, every `w` is a limit of the averages `∫ c(k) σ(k) w dk` with `c`
left-finite. -/
theorem mem_closure_compactAverage_isLeftFinite [IsTopologicalGroup K] [T2Space K]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hσ : Continuous fun p : K × V => σ p.1 p.2)
    (hsep : ∀ x y : K, x ≠ y → ∃ c : C(K, ℂ), IsLeftFinite c ∧ c x ≠ c y) (w : V) :
    w ∈ closure {x | ∃ c : C(K, ℂ), IsLeftFinite c ∧ x = compactAverage μ σ c w} := by
  rw [mem_closure_iff_nhds]
  intro t ht
  have h0 : {y : V | w + y ∈ t} ∈ 𝓝 (0 : V) :=
    (continuous_const_add w).continuousAt.preimage_mem_nhds (by simpa using ht)
  obtain ⟨p, hp, hpt⟩ := exists_continuous_seminorm_ball_subset h0
  obtain ⟨φ, hφ⟩ := exists_seminorm_compactAverage_sub_lt (μ := μ) hσ p hp w
    (by norm_num : (0 : ℝ) < 1 / 2)
  set q : V → ℝ := fun y => p y + p (Complex.I • y) with hq
  have hqc : Continuous q := continuous_seminorm_add_I p hp
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (univ : Set K)).exists_bound_of_continuousOn
    (hqc.comp (continuous_orbit hσ w)).continuousOn
  have hM' : ∀ k, q (σ k w) ≤ M := fun k =>
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hM k (mem_univ k)))
  have hM0 : 0 ≤ M := by
    have := hM 1 (mem_univ 1)
    exact (norm_nonneg _).trans this
  set δ := 1 / (2 * (M + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨c, hc, hcφ⟩ := exists_isLeftFinite_dist_lt hsep φ hδ0
  refine ⟨compactAverage μ σ c w, ?_, c, hc, rfl⟩
  have hsplit : compactAverage μ σ c w - w =
      compactAverage μ σ (c - φ) w + (compactAverage μ σ φ w - w) := by
    rw [sub_eq_add_neg c φ, compactAverage_add_left hσ, ← neg_one_smul ℂ φ,
      compactAverage_smul_left hσ]
    simp only [neg_one_smul]
    abel
  have hdiff : p (compactAverage μ σ (c - φ) w) ≤ δ * M := by
    refine (seminorm_le_integral_of_hasWeakIntegral p hp (continuous_orbit hσ w) (c - φ)
      (hasWeakIntegral_compactAverage hσ (c - φ) w)).trans ?_
    have hint : ∀ g : K → ℝ, Continuous g → Integrable g μ := fun g hg =>
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    refine (integral_mono (hint _ ((c - φ).continuous.norm.mul (hqc.comp (continuous_orbit hσ w))))
      (hint (fun _ => δ * M) continuous_const) fun k => ?_).trans_eq ?_
    · show ‖(c - φ) k‖ * q (σ k w) ≤ δ * M
      refine mul_le_mul ?_ (hM' k) (by positivity) hδ0.le
      exact ((c - φ).norm_coe_le_norm k).trans (by rw [← dist_eq_norm]; exact hcφ.le)
    · simp
  have hδM : δ * M < 1 / 2 := by
    rw [hδ, div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlt : p (compactAverage μ σ c w - w) < 1 := calc
    p (compactAverage μ σ c w - w)
      ≤ p (compactAverage μ σ (c - φ) w) + p (compactAverage μ σ φ w - w) := by
        rw [hsplit]
        exact map_add_le_add p _ _
    _ < 1 / 2 + 1 / 2 := add_lt_add_of_le_of_lt (hdiff.trans hδM.le) hφ
    _ = 1 := by norm_num
  simpa using hpt _ hlt

end Average

end Langlands.Analysis
