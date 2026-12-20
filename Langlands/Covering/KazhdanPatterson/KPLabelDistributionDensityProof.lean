import Langlands.Covering.KazhdanPatterson.KPLabelDistributionDensityStatement
import Langlands.Representation.Archimedean.HarishChandraVectorCharacter
import Langlands.Analysis.ManifoldChartDistribution
import Langlands.Analysis.CompactTestCompleteness
import Mathlib.Analysis.LocallyConvex.Barrelled

/-! # Invariant distribution sums at a fixed central label -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Langlands.KazhdanPatterson
open Filter Function MeasureTheory Set TopologicalSpace
open Langlands.Analysis Langlands.Archimedean Langlands.Geometry.Manifold
open scoped ContDiff Distributions Manifold NNReal _root_.Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Banach-Steinhaus for the finite subsums on a fixed chart compact. -/
private theorem bound_chart_sum {K : Compacts E} {ι : Type}
    (d : ι → 𝓓_{K}(E, ℂ) →L[ℂ] ℂ) (S : 𝓓_{K}(E, ℂ) → ℂ)
    (hs : ∀ g, HasSum (fun i => d i g) (S g)) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g : 𝓓_{K}(E, ℂ),
      ‖S g‖ ≤ C * ∑ j ∈ Finset.range (N + 1), N[ℂ]_{K, j} g := by
  classical
  let : BaireSpace 𝓓_{K}(E, ℂ) := baireSpace_compactSmoothTests K
  let p (s : Finset ι) : 𝓓_{K}(E, ℂ) →L[ℂ] ℂ := ∑ i ∈ s, d i
  have hp (s : Finset ι) (g : 𝓓_{K}(E, ℂ)) :
      p s g = ∑ i ∈ s, d i g := by simp [p]
  have hlim (g : 𝓓_{K}(E, ℂ)) : Tendsto (fun s => p s g) atTop (𝓝 (S g)) := by
    simpa only [hp, HasSum, SummationFilter.unconditional_filter] using hs g
  let q : Unit → Seminorm ℂ ℂ := fun _ => normSeminorm ℂ ℂ
  have hq : WithSeminorms q := norm_withSeminorms ℂ ℂ
  have hBound (k : Unit) (g : 𝓓_{K}(E, ℂ)) :
      BddAbove (range fun s => q k (p s g)) := by
    have hnorm := summable_norm_iff.mpr (hs g).summable
    refine ⟨∑' i : ι, ‖d i g‖, ?_⟩
    rintro _ ⟨s, rfl⟩
    change ‖p s g‖ ≤ _
    rw [hp]
    exact (norm_sum_le _ _).trans (hnorm.sum_le_tsum s (fun i _ => norm_nonneg (d i g)))
  have hEqui := hq.banach_steinhaus (𝓕 := p) hBound
  obtain ⟨a, ha, hpa⟩ :=
    ((hq.uniformEquicontinuous_iff_exists_continuous_seminorm
      (ContinuousLinearMap.toLinearMap ∘ p)).1 hEqui) ()
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_sum_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K) a ha
  refine ⟨s.sup id, C, C.2, fun g => ?_⟩
  calc
    ‖S g‖ ≤ a g := le_of_tendsto (hlim g).norm (Eventually.of_forall fun t => hpa t g)
    _ ≤ (C : ℝ) * ∑ j ∈ s, N[ℂ]_{K, j} g := by
      let r := ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K
      have hsum : (∑ j ∈ s, r j) g = ∑ j ∈ s, r j g := by
        change FunLike.coeAddMonoidHom _ _ _ (∑ j ∈ s, r j) g = _
        rw [map_sum, Finset.sum_apply]
        rfl
      have h := hC g
      change a g ≤ (C • ∑ j ∈ s, r j) g at h
      simpa only [smul_apply, NNReal.smul_def, smul_eq_mul, hsum] using h
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ C.2
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun j hj => Finset.mem_range_succ_iff.2 (Finset.le_sup (f := id) hj)
      · exact fun j _ _ => apply_nonneg _ _

variable [FiniteDimensional ℝ E] {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
local notation "I" => 𝓘(ℝ, E)
local notation "Test" => ManifoldTestFunction I G

omit [FiniteDimensional ℝ E] [SecondCountableTopology G] in
private theorem isDistribution_sum {ι : Type} (D : ι → Test →ₗ[ℂ] ℂ)
    (hD : ∀ i, IsConjugationInvariantDistribution I (D i))
    (S : Test →ₗ[ℂ] ℂ) (hs : ∀ f, HasSum (fun i => D i f) (S f)) :
    ManifoldTestFunction.IsDistribution S := by
  intro x L hL hTarget
  let K : Compacts E := ⟨L, hL⟩
  let d (i : ι) := (hD i).1.chartFixedSupportCLM I x (K := K) hTarget
  let lift := ManifoldTestFunction.ofChartTest I x K hTarget
  obtain ⟨N, C, hC, hbound⟩ := bound_chart_sum d (fun g => S (lift g)) (fun g => hs (lift g))
  refine ⟨N, C, hC, fun f hf => ?_⟩
  let g := ManifoldTestFunction.toChartTest I x K hTarget f hf
  have heq : lift g = f := ManifoldTestFunction.ofChartTest_toChartTest I x K hTarget f hf
  have h : ‖S (lift g)‖ ≤ C * ∑ j ∈ Finset.range (N + 1), N[ℂ]_{K, j} g := hbound g
  rw [heq] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hC)
  exact ManifoldTestFunction.seminorm_toChartTest_le I x K hTarget f hf j

/-- Extend the smooth regular representative of the sum across the singular set. -/
private theorem eigenDensity [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] (hclass : IsHarishChandraClass (G := G) I)
    (S : Test →ₗ[ℂ] ℂ) (hS : IsHarishChandraInvariantEigendistribution I S) :
    ∃ Θ : G → ℂ, LocallyIntegrable Θ μ ∧
      ContMDiffOn I 𝓘(ℝ, ℂ) ∞ Θ {g | IsHarishChandraRegular I g} ∧
      ∀ f : Test, S f = ∫ x, f.val x * Θ x ∂μ := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  obtain ⟨Θ, hΘ⟩ := HasSmoothLocalHaarDensityOn.exists_smoothHaarRepresentative I μ
    (hS.hasSmoothLocalHaarDensityOn_regular I hclass μ)
  obtain ⟨c, hc⟩ := hS.2 (harishChandraCasimir I hclass) (fun u =>
    ((Subalgebra.mem_center_iff.mp (harishChandraCasimir_mem_center I hclass)) u).symm)
  have hCas : IsHarishChandraCasimirEigenDistribution I hclass S c := ⟨hS.1, hc⟩
  have hb := IsSmoothHaarRepresentativeOn.hasLocalCartanExponentialBound μ hclass hS hΘ
  have hloc (g : G) : ∃ U : Opens G, g ∈ U ∧ ∃ η : G → ℂ,
      IsLocalHaarRepresentativeOn I μ S U η := by
    obtain ⟨a, ha, hlim⟩ := hasSplitAdjointConjugacyLimit I hclass g
    have hba : HasLocalRegularDiscriminantBound I Θ a := by
      apply HasToralExponentialBounds.localRegularDiscriminantBound I hclass μ hS.1 hΘ a ha
      intro C hCa hC hd
      exact hb C a hCa hC hd
    obtain ⟨U, hU, η, hη⟩ := hCas.exists_localHaar_of_bound I hclass μ a ha hΘ hba
    obtain ⟨_, hk, k, rfl⟩ := mem_closure_iff.mp hlim U U.isOpen hU
    let V : Opens G := ⟨(fun y : G => k * y * k⁻¹) ⁻¹' (U : Set G),
      U.isOpen.preimage (contMDiff_conjugation I k).continuous⟩
    exact ⟨V, hk, _, hη.conjugation I μ hclass hS.1 k⟩
  have hRae : ∀ᵐ x ∂μ, IsHarishChandraRegular I x :=
    ae_iff.mpr (measure_zero_not_isHarishChandraRegular_of_harishChandraClass I hclass μ)
  obtain ⟨hint, hrep⟩ := hΘ.extend_of_local I μ (isOpen_setOf_isHarishChandraRegular I) hRae hloc
  exact ⟨Θ, hint, hΘ.1, hrep⟩

/-- Summation at a common infinitesimal character preserves Haar representability. -/
theorem kpLabelDistributionDensity : KPLabelDistributionDensityStatement := by
  intro E _ _ _ G _ _ _ _ _ _ _ _ μ _ hclass _ ι D hD hz hs
  let S : ManifoldTestFunction 𝓘(ℝ, E) G →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∑' i, D i f
      map_add' := fun f g => by
        simp only [map_add]
        exact (hs f).tsum_add (hs g)
      map_smul' := fun c f => by
        simp only [map_smul, RingHom.id_apply, smul_eq_mul]
        exact tsum_mul_left }
  have hsum (f : ManifoldTestFunction 𝓘(ℝ, E) G) : HasSum (fun i => D i f) (S f) := (hs f).hasSum
  have hS : IsHarishChandraInvariantEigendistribution 𝓘(ℝ, E) S := by
    refine ⟨⟨isDistribution_sum D hD S hsum, ?_⟩, ?_⟩
    · intro g f
      exact tsum_congr (fun i => (hD i).2 g f)
    · intro z hcentral
      obtain ⟨c, hc⟩ := hz z hcentral
      refine ⟨c, fun f => ?_⟩
      exact (tsum_congr (fun i => hc i f)).trans tsum_mul_left
  obtain ⟨Θ, hint, hsm, hrep⟩ := eigenDensity μ hclass S hS
  exact ⟨Θ, hint, hsm, fun f => (hrep f) ▸ hsum f⟩

end Langlands.KazhdanPatterson
