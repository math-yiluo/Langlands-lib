import Langlands.Covering.KazhdanPatterson.KPWeightedHecke
import Langlands.Representation.IrreducibleIsotypicEmbedding
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section

namespace Langlands.KazhdanPatterson.WeightedTrace

open MeasureTheory HarmonicAnalysis Character Filter
open scoped InnerProductSpace Topology

universe uP uG uW uI

set_option maxHeartbeats 1500000 in
/-- An irreducible product character occurring as a nonzero multiple on the
right of a convergent, complex-weighted identity must be represented by one
of the tuples on the left if those factors admit unitary embeddings. -/
theorem productOccurrence
    {P : Type uP} [Fintype P] {G : P → Type uG} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    {W : P → Type*} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (σ : ∀ v, Representation ℂ (G v) (W v)) (hσ : ∀ v, IsAdmissible (σ v))
    {ι : Type uI} {U : ι → P → Type uW} [∀ i v, AddCommGroup (U i v)]
    [∀ i v, Module ℂ (U i v)] (π : ∀ i v, Representation ℂ (G v) (U i v))
    (hπ : ∀ i v, IsAdmissible (π i v))
    (hiσ : ∀ v, (σ v).IsIrreducible) (hi : ∀ i v, (π i v).IsIrreducible)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : ∀ v, Representation ℂ (G v) E)
    (hu : ∀ v g x y, ⟪ρ v g x, ρ v g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (he : ∀ i v, ∃ T : U i v →ₗ[ℂ] E, T ≠ 0 ∧ ∀ g x, T (π i v g x) = ρ v g (T x))
    (a : ι → ℂ) (b : ℂ) (hb : b ≠ 0)
    (heq : ∀ f : ∀ v, SchwartzBruhat (G v),
      HasSum (fun i => a i * ∏ v, distribution (μ v) (π i v) (hπ i v) (f v))
        (b * ∏ v, distribution (μ v) (σ v) (hσ v) (f v))) :
    ∃ i : ι, ∀ v, Nonempty ((π i v).Equiv (σ v)) := by
  classical
  choose T hT hmap using he
  have hinj (i : ι) (v : P) : Function.Injective (T i v) := by
    have := hi i v
    let L : (π i v).IntertwiningMap (ρ v) := ⟨T i v, fun g => LinearMap.ext (hmap i v g)⟩
    have hL : L ≠ 0 := fun h => hT i v (congrArg Representation.IntertwiningMap.toLinearMap h)
    exact IsotypicEmbedding.injective_equivLinearMapAsModule _ _ L hL
  let : ∀ i v, NormedAddCommGroup (U i v) := fun i v =>
    NormedAddCommGroup.induced _ _ (T i v) (hinj i v)
  let : ∀ i v, InnerProductSpace ℂ (U i v) := fun i v => InnerProductSpace.induced (T i v)
  have unitary (i : ι) (v : P) (g : G v) (x y : U i v) :
      ⟪π i v g x, π i v g y⟫_ℂ = ⟪x, y⟫_ℂ := by
    change ⟪T i v (π i v g x), T i v (π i v g y)⟫_ℂ = ⟪T i v x, T i v y⟫_ℂ
    rw [hmap, hmap, hu]
  choose f₀ d hd htest using fun v => localTests (μ v) (fun i => π i v)
    (fun i => hπ i v) (fun i => hi i v) (fun i => unitary i v) (σ v) (hσ v) (hiσ v)
  choose f hf hz hbound using fun s v => htest v s
  let term := fun (t : ∀ v, SchwartzBruhat (G v)) i =>
    a i * ∏ v, distribution (μ v) (π i v) (hπ i v) (t v)
  have hsum : Summable (fun i => ‖term f₀ i‖ * (3 : ℝ) ^ Fintype.card P) :=
    (heq f₀).summable.norm.mul_right _
  by_contra! hmiss
  have hlim : Tendsto (fun s => ∑' i, term (f s) i) atTop (𝓝 (∑' _ : ι, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun i => ?_) (Eventually.of_forall ?_)
    · obtain ⟨v, hv⟩ := hmiss i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
      have his : i ∈ s := hs (Finset.mem_singleton_self i)
      exact (show term (f s) i = 0 by
        unfold term
        rw [Finset.prod_eq_zero (Finset.mem_univ v) (hz s v i his (not_nonempty_iff.mpr hv)), mul_zero]).symm
    · intro s i
      unfold term
      rw [norm_mul, norm_mul, norm_prod, norm_prod, mul_assoc, mul_comm _ ((3 : ℝ) ^ _)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      convert Finset.prod_le_prod₀ (s := Finset.univ) (fun v _ => norm_nonneg (distribution (μ v) (π i v) (hπ i v) (f s v)))
        (fun v _ => hbound s v i) using 1
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hval (s : Finset ι) : ∑' i, term (f s) i = b * ∏ v, d v := by
    simpa only [term, hf] using (heq (f s)).tsum_eq
  simp only [hval, tsum_zero] at hlim
  exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun v _ => hd v)
    (tendsto_nhds_unique tendsto_const_nhds hlim)

end Langlands.KazhdanPatterson.WeightedTrace
