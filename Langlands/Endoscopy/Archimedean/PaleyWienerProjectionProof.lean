import Langlands.Endoscopy.Archimedean.PaleyWienerProjection

/-! # Convergence of finite Paley–Wiener truncations -/

noncomputable section
open scoped Classical Topology NNReal
open Filter

namespace Langlands.Endoscopy.Archimedean.PW
namespace Data

variable {I : Type*} (P : Data I)

theorem isClosed_supported (s : Set I) : IsClosed (P.supported s : Set P.Space) := by
  have he : (P.supported s : Set P.Space) =
      ⋂ i, ⋂ (_ : i ∉ s), ⋂ w, {f | P.eval i w f = 0} := by
    ext f
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, mem_supported]
    exact ⟨fun hf i hi w => congrFun (hf i hi) w, fun hf i hi => funext (hf i hi)⟩
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun w =>
    isClosed_eq (P.eval i w).continuous continuous_const

theorem project_add_compl (s : Set I) (f : P.Space) :
    P.project s f + P.project sᶜ f = f := by
  apply P.read_injective
  funext i
  by_cases hi : i ∈ s <;> simp [read_project, hi]

theorem isCompl_supported (s : Set I) : IsCompl (P.supported s) (P.supported sᶜ) := by
  constructor
  · refine Submodule.disjoint_def.mpr fun f hs ht => P.read_injective ?_
    rw [map_zero]
    funext i
    by_cases hi : i ∈ s
    · exact ht i (by simpa using hi)
    · exact hs i hi
  · rw [codisjoint_iff, eq_top_iff]
    exact fun f _ => Submodule.mem_sup.mpr ⟨_, P.project_mem_supported s f,
      _, P.project_mem_supported sᶜ f, P.project_add_compl s f⟩

theorem sum_project_singleton (s : Finset I) (f : P.Space) :
    ∑ i ∈ s, P.project {i} f = P.project (s : Set I) f := by
  apply P.read_injective
  rw [map_sum]
  funext j
  simp [Finset.sum_apply, read_project]

/-- One extra power in the defining estimate controls the discarded coordinates. -/
theorem tendsto_projectStage (hP : P.FiniteSublevels) (r : Radius) (f : P.Stage r) :
    Tendsto (fun s : Finset I => P.projectStage (s : Set I) r f) atTop (𝓝 f) := by
  rw [(P.withSeminorms r).tendsto_nhds_atTop]
  intro N ε hε
  obtain ⟨K,_,hK⟩ := (P.readStage_full f).2 (N + 1)
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let small := hP (K / δ)
  refine ⟨small.toFinset, fun s hs => ?_⟩
  refine lt_of_le_of_lt (P.seminorm_le r Set.univ N _ hδ.le ?_) (half_lt_self hε)
  rintro ⟨i,w⟩ _
  rw [pointSeminorm_apply, map_sub, Pi.sub_apply, readStage_projectStage]
  by_cases hi : i ∈ s
  · simpa [hi] using hδ.le
  simp only [Finset.mem_coe, hi, ↓reduceIte, zero_sub, Pi.neg_apply, norm_neg]
  have hb : K / δ < P.size i := lt_of_not_ge fun h =>
    hi (hs (small.mem_toFinset.mpr h))
  have ht : K < (1 + (P.size i : ℝ) + ‖w‖) * δ := by
    apply (div_lt_iff₀ hδ).mp
    exact hb.trans_le <| le_trans (le_add_of_nonneg_left zero_le_one)
      (le_add_of_nonneg_right (norm_nonneg _))
  apply le_of_mul_le_mul_left _ (show 0 < 1 + (P.size i : ℝ) + ‖w‖ by positivity)
  refine le_trans ?_ ((hK i w).trans ht.le)
  unfold weight
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem tendsto_project (hP : P.FiniteSublevels) (f : P.Space) :
    Tendsto (fun s : Finset I => P.project (s : Set I) f) atTop (𝓝 f) := by
  obtain ⟨r,hr⟩ := (show ↥P.space from f).property
  let g : P.Stage r := (⟨P.read f,hr⟩ : ↥(P.stage r))
  exact ((P.continuous_incl r).tendsto g).comp (P.tendsto_projectStage hP r g)

theorem hasSum_project (hP : P.FiniteSublevels) (f : P.Space) :
    HasSum (fun i => P.project {i} f) f := by
  change Tendsto (fun s : Finset I => ∑ i ∈ s, P.project {i} f) atTop (𝓝 f)
  simp_rw [sum_project_singleton]
  exact P.tendsto_project hP f

theorem supported_le_closed (hP : P.FiniteSublevels) (s : Set I)
    (T : Submodule ℂ P.Space) (hT : IsClosed (T : Set P.Space))
    (hs : ∀ i ∈ s, P.supported {i} ≤ T) : P.supported s ≤ T := by
  intro f hf
  apply hT.mem_of_tendsto (P.tendsto_project hP f)
  refine Eventually.of_forall fun t => ?_
  rw [← sum_project_singleton]
  refine T.sum_mem fun i _ => ?_
  by_cases hi : i ∈ s
  · exact hs i hi (P.project_mem_supported {i} f)
  · have hz : P.project {i} f = 0 := by
      apply P.read_injective
      funext j
      by_cases hj : j = i
      · subst j
        simp [read_project, hf i hi]
      · simp [read_project, hj]
    exact hz.symm ▸ T.zero_mem

end Data

theorem paleyWienerProjection : PaleyWienerProjectionStatement := by
  intro I P s
  exact ⟨P.isClosed_supported s, P.isCompl_supported s, P.project_add_compl s,
    fun hP => ⟨P.hasSum_project hP, P.supported_le_closed hP s⟩⟩

end Langlands.Endoscopy.Archimedean.PW
