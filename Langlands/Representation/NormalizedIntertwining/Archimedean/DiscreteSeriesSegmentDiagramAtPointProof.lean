import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorDominant

/-! # The discrete series segment diagram at a point over ℝ and ℂ -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.LocalFactor.Archimedean SingleTranslation
open private lowerEndpoint upperEndpoint from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem induced_of_positive {d : RealBlock} (ht : 0 < realDiscreteParameter d) :
    ∃ c, d = .induced c := by
  cases d with
  | character c => simp [realDiscreteParameter] at ht
  | induced c => exact ⟨c,rfl⟩

/-- The real upper lattice case with a rank-two discrete series on the long
segment. Compare the discrete parameters to select the translation. -/
theorem realLongDiscreteSwap : RealLongDiscreteSwap := by
  intro n k δ J x t hδ hJ hn _ hk hlat g hgap _
  choose d hd hu hz using fun a => (hδ a).2
  have he : t = realDiscreteParameter ∘ d := funext fun a => (hz a).symm
  subst t
  have hpos := ((realDiscreteParameter_rank (hd 0) (hu 0)).resolve_left fun h => by omega).2
  have hbound : g ≤ |realDiscreteParameter (d 0) - realDiscreteParameter (d 1)| :=
    realLatticeUpperEndpointsBound n k δ x (realDiscreteParameter ∘ d) (fun a => (hδ a).2) hlat hgap
  have hg : 0 ≤ g := by rcases hgap with h|h <;> linarith
  rcases le_or_gt (realDiscreteParameter (d 1)) (realDiscreteParameter (d 0)) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hbound
    obtain ⟨c,hc⟩ := induced_of_positive hpos
    rw [hc,realDiscreteParameter] at hbound h
    refine realDualExteriorIteration n k δ J x d 0 1 c (fun i => (hδ i).1) hd hu hJ (by decide)
      hn hc ?_ (Or.inl ?_)
    · simp only [g,upperEndpoint,lowerEndpoint,hk,Nat.cast_zero] at hg ⊢
      linarith
    · unfold g at hbound
      linarith
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h.le)] at hbound
    have hp (i : Fin 2) : 0 < realDiscreteParameter (d i) := by
      rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
      · exact hpos
      · exact hpos.trans h
    have hr (i : Fin 2) : n i = 1 :=
      ((realDiscreteParameter_rank (hd i) (hu i)).resolve_left (fun h => (hp i).ne' h.2)).1
    choose c hc using fun i => induced_of_positive (hp i)
    refine realDualExteriorDominant n k δ J x c (fun i => (hδ i).1) ?_ ?_ hJ hr hk hg ?_
    · intro i; rw [← hc i]; exact hd i
    · intro i; rw [← hc i]; exact hu i
    · rw [hc 0,hc 1,realDiscreteParameter,realDiscreteParameter] at hbound
      exact hbound

/-- Mœglin–Waldspurger, Lemma I.8 (ii), point assertions for discrete
series over the real and complex fields. -/
theorem discreteSeriesSegmentDiagramAtPoint : DiscreteSeriesSegmentDiagramAtPointStatement :=
  realLongDiscreteSwapReduction realLongDiscreteSwap

#check discreteSeriesSegmentDiagramAtPoint

end Langlands.NormalizedIntertwining.Archimedean
