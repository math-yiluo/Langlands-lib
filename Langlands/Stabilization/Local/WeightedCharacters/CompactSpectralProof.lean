import Langlands.Stabilization.Local.WeightedCharacters.CompactSpectral
import Langlands.Stabilization.Local.WeightedCharacters.CompactComparisonProof
import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-! # Fourier comparison and uniqueness on complex lines -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory Filter Classical Finset
open scoped Topology

universe u v w x z r

variable {Λ : Type w} [PartialOrder Λ] [Fintype Λ]
    {A : Λ → Tests.{u,v}} {B : Λ → Tests.{x,z}}
    {Ω : Type r} [MeasurableSpace Ω]

omit [PartialOrder Λ] [Fintype Λ] in
private lemma contour_sub_sum (μ : Measure Ω) (e F : Ω → ℂ) (s : Finset Λ) (G : Λ → Ω → ℂ)
    {a : ℂ} {b : Λ → ℂ}
    (hF : Integrable (fun t => Complex.exp (-e t) * F t) μ ∧ contourCoefficient μ e F = a)
    (hG : ∀ i ∈ s, Integrable (fun t => Complex.exp (-e t) * G i t) μ ∧
      contourCoefficient μ e (G i) = b i) :
    Integrable (fun t => Complex.exp (-e t) * (F t - ∑ i ∈ s, G i t)) μ ∧
      contourCoefficient μ e (fun t => F t - ∑ i ∈ s, G i t) = a - ∑ i ∈ s, b i := by
  let R := fun i t => Complex.exp (-e t) * G i t
  have hi : ∀ i ∈ s, Integrable (R i) μ := fun i h => (hG i h).1
  unfold contourCoefficient
  simp only [mul_sub, Finset.mul_sum]
  refine ⟨hF.1.sub (integrable_finsetSum s hi), ?_⟩
  rw [integral_sub hF.1 (integrable_finsetSum s hi), integral_finsetSum s hi]
  exact congrArg₂ (· - ·) hF.2 (sum_congr rfl fun i h => (hG i h).2)

namespace CharacterMaps

variable (D : CharacterMaps A B)

private lemma on_representative (K : ∀ g, (A g).Test →ₗ[ℂ] ℂ) (g : Λ) (q : (A g).Q) :
    D.compactInvariant K g q = K g (CompactSystem.representative (A g) q) -
      ∑ l ∈ univ.filter (· < g), D.compactInvariant K l
        (D.compact.cφ l g (CompactSystem.representative (A g) q)) := by
  unfold compactInvariant CompactSystem.compactTheta
  rw [WellFounded.fix_eq]
  unfold CompactSystem.step
  rw [sum_filter]
  simp only [dite_eq_ite, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sum_apply]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  split <;> rfl

lemma compactInvariant_contour (μ : Measure Ω) (e : Ω → ℂ)
    (K : Ω → ∀ g, (A g).Test →ₗ[ℂ] ℂ) (J : ∀ g, (A g).Test →ₗ[ℂ] ℂ)
    (h : ∀ g f, Integrable (fun t => Complex.exp (-e t) * K t g f) μ ∧
      contourCoefficient μ e (fun t => K t g f) = J g f) (g : Λ) (q : (A g).Q) :
    Integrable (fun t => Complex.exp (-e t) * D.compactInvariant (K t) g q) μ ∧
      contourCoefficient μ e (fun t => D.compactInvariant (K t) g q) = D.compactInvariant J g q := by
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    let f := CompactSystem.representative (A g) q
    let test := fun l => D.compact.cφ l g f
    simp only [D.on_representative _ g q]
    exact contour_sub_sum μ e (fun t => K t g f) (univ.filter (· < g))
      (fun l t => D.compactInvariant (K t) l (test l)) (b := fun l => D.compactInvariant J l (test l))
      (h g f) (fun l hl => ih l (mem_filter.mp hl).2 (test l))

lemma compactInvariant_meromorphic (K : ℂ → ∀ g, (A g).Test →ₗ[ℂ] ℂ)
    (h : ∀ g f, Meromorphic (fun s => K s g f)) (g : Λ) (q : (A g).Q) :
    Meromorphic (fun s => D.compactInvariant (K s) g q) := by
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    simp only [D.on_representative _ g q]
    intro s
    apply (h g _ s).sub
    exact MeromorphicAt.fun_sum (fun l hl => ih l (mem_filter.mp hl).2 _ s)

end CharacterMaps

lemma meromorphic_eq_of_real {F T : ℂ → ℂ} (hF : Meromorphic F) (hT : Meromorphic T)
    (hr : ∀ t : ℝ, F t = T t) (s : ℂ) :
    F =ᶠ[𝓝[≠] s] T ∧ (ContinuousAt F s → ContinuousAt T s → F s = T s) := by
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := ({0} : Set ℝ)ᶜ)
        (Complex.continuous_ofReal.continuousAt (x := 0))
    · exact eventually_nhdsWithin_iff.mpr (.of_forall fun t h => Complex.ofReal_ne_zero.mpr h)
  have hm : MeromorphicOn (F - T) Set.univ := fun z _ => (hF z).sub (hT z)
  have h0 : meromorphicOrderAt (F - T) 0 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    apply ((hF 0).sub (hT 0)).frequently_zero_iff_eventuallyEq_zero.mp
    exact ht.frequently (.of_forall fun t => sub_eq_zero.mpr (hr t))
  have hs := hm.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 0) (Set.mem_univ s) h0
  have he : F =ᶠ[𝓝[≠] s] T := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp hs] with z hz using sub_eq_zero.mp hz
  exact ⟨he, fun hf hg => ((hf.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hg).mp he).eq_of_nhds⟩

theorem compactSpectral : CompactSpectralStatement.{u,v,w,x,z,r} := by
  intro Λ _ _ A B D θ hθ
  obtain ⟨_, _, _, hc, ht⟩ := compactComparison D θ hθ
  constructor
  · intro Ω _ μ e K J I hI h g q
    rw [← (hc J I hI).2.2]
    exact D.compactInvariant_contour μ e K (fun l => (J l).comp (D.incl l)) h g q
  · intro K m τ hK h g q
    have hm := D.compactInvariant_meromorphic K hK g q
    have he : ∀ t : ℝ, D.compactInvariant (K t) g q = τ t (θ m g q) := by
      intro t
      rw [show K t = fun l => (τ t).comp (D.phi m l) from funext (h t), (ht m (τ t)).2.2.2.2 g]
      rfl
    exact ⟨hm, he, fun T hT hτ => meromorphic_eq_of_real hm hT (fun t => (he t).trans (hτ t).symm)⟩

end Langlands.Stabilization.Local.WeightedCharacters
