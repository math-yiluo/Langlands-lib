import Langlands.Covering.KazhdanPatterson.KPDiscreteManifoldMomentReductionStatement
import Langlands.Representation.Archimedean.FiniteIndexInductionDecomposition
import Langlands.Representation.Archimedean.HarishChandraIntegratedTraceClass
import Langlands.Representation.Archimedean.UnitaryWhittakerCoefficient

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped InnerProductSpace ContDiff Manifold

private theorem trace_columns {V κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (b : HilbertBasis κ ℂ V) (A : V →L[ℂ] V)
    (ht : IsTraceClass (A.adjoint.comp A)) :
    Summable (fun j => ‖A (b j)‖ ^ 2) ∧
      operatorTrace (A.adjoint.comp A) = ((∑' j, ‖A (b j)‖ ^ 2 : ℝ) : ℂ) := by
  have hd (j : κ) : ⟪b j, (A.adjoint.comp A) (b j)⟫_ℂ = (‖A (b j)‖ ^ 2 : ℝ) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  obtain ⟨hs, h⟩ := operatorTraceBasis V _ κ b ht
  simp only [hd, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hs
  refine ⟨hs, ?_⟩
  rw [h, traceIn, Complex.ofReal_tsum]
  exact tsum_congr hd

private theorem columns {V κ T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [AddCommGroup T] [Module ℂ T] (b : HilbertBasis κ ℂ V)
    (A : T →ₗ[ℂ] (V →L[ℂ] V)) (ht : ∀ t, IsTraceClass ((A t).adjoint.comp (A t))) :
    ∃ u : T →ₗ[ℂ] lp (fun _ : κ => V) 2, (∀ t j, u t j = A t (b j)) ∧
      ∀ t, operatorTrace ((A t).adjoint.comp (A t)) = (‖u t‖ ^ 2 : ℝ) := by
  let u : T →ₗ[ℂ] lp (fun _ : κ => V) 2 :=
    { toFun t := ⟨fun j => A t (b j), memℓp_gen (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (trace_columns b (A t) (ht t)).1)⟩
      map_add' s t := lp.ext (funext fun j => by
        change A (s + t) (b j) = A s (b j) + A t (b j)
        rw [map_add, add_apply])
      map_smul' c t := lp.ext (funext fun j => by
        change A (c • t) (b j) = c • A t (b j)
        rw [map_smul, smul_apply]) }
  refine ⟨u, fun _ _ => rfl, fun t => ?_⟩
  have he := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (u t)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at he
  rw [he]
  exact (trace_columns b (A t) (ht t)).2

section Lie
variable {E M G V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] (J : ModelWithCorners ℝ E M)
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace M G] [LieGroup J ∞ G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (σ : G →* (V →L[ℂ] V)) (hc : IsContinuousRepresentation σ)

private theorem detect_column (v : V) (hv : v ≠ 0) :
    ∃ t, integratedManifoldTestAction J σ hc μ t v ≠ 0 := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  have := J.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace M G
  have h : Continuous (fun g => σ g v) := hc.comp (continuous_id.prodMk continuous_const)
  by_contra! hz
  have ha : (fun g => σ g v) =ᵐ[μ] fun _ => 0 := by
    apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero J h.locallyIntegrable
    intro f hf hs
    let t : ManifoldTestFunction J G := ⟨fun g => (f g : ℂ),
      Complex.ofRealCLM.contDiff.contMDiff.comp hf, hs.comp_left Complex.ofReal_zero⟩
    have he := hz t
    rw [integratedManifoldTestAction_apply] at he
    simpa only [t, Complex.coe_smul] using he
  apply hv
  simpa using congrFun (Measure.eq_of_ae_eq ha h continuous_const) 1

omit [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G] [LieGroup J ∞ G] in
private theorem map_column {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [CompleteSpace U] (π : G →* (U →L[ℂ] U)) (hp : IsContinuousRepresentation π)
    (e : V ≃ₗᵢ[ℂ] U) (he : ∀ g x, e (σ g x) = π g (e x))
    (t : ManifoldTestFunction J G) (v : V) :
    e (integratedManifoldTestAction J σ hc μ t v) = integratedManifoldTestAction J π hp μ t (e v) := by
  have h : Continuous (fun g => σ g v) := hc.comp (continuous_id.prodMk continuous_const)
  have hi : Integrable (fun g => (t : G → ℂ) g • σ g v) μ :=
    (t.contMDiff.continuous.smul h).integrable_of_hasCompactSupport t.hasCompactSupport.smul_right
  simp only [integratedManifoldTestAction_apply]
  calc
    _ = ∫ g, e ((t : G → ℂ) g • σ g v) ∂μ :=
      (e.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hi).symm
    _ = _ := by simp only [map_smul, he]

end Lie

set_option maxHeartbeats 1300000 in
/-- The basis columns of the integrated actions give the maps into Hilbert sums. -/
theorem kpDiscreteManifoldMomentReduction : KPDiscreteManifoldMomentReductionStatement := by
  classical
  intro W I L F p E _ _ _ M _ J G _ _ _ _ _ _ _ _ μ _ H _ _ _ σ hc hσ hirr A B ht d z hz hm
  choose κ b _ using fun k => exists_hilbertBasis ℂ (H k)
  choose u hu htr using fun k => columns (b k) (A k) (ht k)
  refine ⟨G, inferInstance, ManifoldTestFunction J G, inferInstance, inferInstance,
    H, inferInstance, inferInstance, inferInstance, σ, (fun k => ↥(κ k)), u, d, z, ?_, ?_, ?_, ?_, hz, ?_⟩
  · intro k g x
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hσ, ← norm_eq_sqrt_re_inner]
  · intro g t
    refine ⟨leftTranslateManifoldTest J g t, fun k j => ?_⟩
    rw [hu, hu]
    unfold A
    rw [integratedManifoldTestAction_leftTranslate]
    rfl
  · intro i hzero
    let k : I ⊕ L := .inl i
    let : Nontrivial (H k) := (hirr k).1
    obtain ⟨v, hv⟩ := exists_ne (0 : H k)
    have hex : ∃ j, (b k).repr v j ≠ 0 := by
      by_contra! h
      apply hv
      apply (b k).repr.injective
      rw [map_zero]
      exact lp.ext (funext h)
    obtain ⟨j, -⟩ := hex
    have hb : b k j ≠ 0 := norm_pos_iff.mp (by rw [(b k).orthonormal.norm_eq_one]; exact zero_lt_one)
    obtain ⟨t, hne⟩ := detect_column J μ (σ k) (hc k) (b k j) hb
    apply hne
    change A k t (b k j) = 0
    change u k = 0 at hzero
    rw [← hu, hzero]
    rfl
  · intro i l T hn hT t
    let a : I ⊕ L := .inr l
    let c : I ⊕ L := .inl i
    obtain ⟨e, he⟩ := exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner
      (σ a) (σ c) (hσ a) (hσ c) (hirr a) (hirr c) ⟨T, hT⟩ hn
    have ht' : operatorTrace (B c t) = operatorTrace (B a t) := by
      rw [(trace_columns (isometryHilbertBasis e (b a)) (A c t) (ht c t)).2,
        (trace_columns (b a) (A a t) (ht a t)).2]
      congr 1
      refine tsum_congr fun j => ?_
      rw [isometryHilbertBasis_apply]
      unfold A
      rw [← map_column J μ (σ a) (hc a) (σ c) (hc c) e he, e.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply Complex.ofReal_injective
    exact (htr c t).symm.trans (ht'.trans (htr a t))
  · intro r f t
    have h := hm r f t
    have htrace (k) : operatorTrace (B k t) = (‖u k t‖ ^ 2 : ℝ) := htr k t
    simp_rw [htrace] at h
    exact h

section Admissible

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsInvInvariant]
  {K : Subgroup G}

local notation "J" => 𝓘(ℝ, E)
local notation "Test" => ManifoldTestFunction J G

private theorem exists_square_test {D : Type}
    (π : D → IrreducibleUnitaryHilbertRepresentation.{0,0} G K) (f : Test) :
    ∃ t : Test, ∀ k, (π k).integratedAction J μ t =
      ((π k).integratedAction J μ f).adjoint.comp ((π k).integratedAction J μ f) := by
  let a : smoothCompactKernels E G := ⟨f.val, f.contMDiff, f.hasCompactSupport⟩
  refine ⟨gardingKernelConvolution μ (adjointGardingKernel a) a, fun k => ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  let A := gardingIntegralLinearMap (A := E) μ (π k).action (π k).continuous_action
  change ⟪(A (gardingKernelConvolution μ (adjointGardingKernel a) a) v : (π k).Space), w⟫_ℂ = _
  unfold A
  rw [gardingIntegral_convolution μ _ _ (π k).unitary]
  exact inner_adjointGardingIntegral μ _ _ (π k).unitary a _ w

set_option maxHeartbeats 1500000 in
/-- On a Lie group with finitely many components and inversion-invariant Haar
measure, ordinary test traces of admissible irreducible unitary actions suffice. -/
theorem KPDiscreteSquareComparison.of_manifold_traces [CompactSpace K]
    [Finite (ConnectedComponents G)] {W I L F : Type} {p : F → I ⊕ L → ℂ}
    (π : I ⊕ L → IrreducibleUnitaryHilbertRepresentation.{0,0} G K)
    (d : I ⊕ L → ℝ) (z : L → ℂ) (hz : ∀ l, ‖z l‖ = 1)
    (hm : ∀ (r : ℝ) (f : F) (t : Test), KPDiscreteHeckeMoment W (fun k : I ⊕ L =>
      if d k = r then Sum.elim (fun _ => (1 : ℂ)) (fun l => -z l) k * p f k *
        operatorTrace ((π k).integratedAction J μ t) else 0)) : KPDiscreteSquareComparison W I L F p := by
  have h (k : I ⊕ L) (t : Test) : integratedManifoldTestAction J (π k).action
      (π k).continuous_action μ t = (π k).integratedAction J μ t := ContinuousLinearMap.ext fun _ => rfl
  refine kpDiscreteManifoldMomentReduction W I L F p E E J G μ (fun k => (π k).Space)
    (fun k => (π k).action) (fun k => (π k).continuous_action) (fun k => (π k).unitary)
    (fun k => (π k).irreducible) ?_ d z hz ?_
  · intro k t
    obtain ⟨u, hu⟩ := exists_square_test μ π t
    simp_rw [h, ← hu]
    exact (π k).isTraceClass_integratedAction_of_finiteComponents J μ u
  · intro r f t
    obtain ⟨u, hu⟩ := exists_square_test μ π t
    simp_rw [h, ← hu]
    exact hm r f u

end Admissible

end Langlands.KazhdanPatterson
