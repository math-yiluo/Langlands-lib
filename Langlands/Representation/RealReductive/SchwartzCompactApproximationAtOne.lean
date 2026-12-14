import Langlands.Representation.RealReductive.SchwartzCompactApproximationAtOneStatement
import Langlands.Representation.RealReductive.SchwartzCompactApproximation

set_option autoImplicit false
open Filter Topology

namespace Langlands.RealReductive
open RealReductiveGroup SchwartzCutoff
open private exists_scale exists_profile factor Decays decay_mixed smooth_product
  Decays.finite Decays.limit scaled closed_pair from
  Langlands.Representation.RealReductive.SchwartzCompactApproximation

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

/-- The ambient bump construction works without a connectedness condition and eventually
leaves the value at one unchanged. -/
theorem schwartzCompactApproximationAtOne
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) :
    SchwartzCompactApproximationAtOneStatement R := by
  intro d f hf
  let := R.t2Space
  choose a ha0 ha using exists_scale R
  obtain ⟨F, hF, h1⟩ := exists_profile (A × A)
  let err := fun n => factor R (a n) F * f
  have hdec (l r : List R.zeroGroupLieAlgebra) (s : ℝ) :
      Decays fun n => schwartzDerivativeSeminorm d l r s (err n) :=
    decay_mixed d a ha s l r hf hF
  refine ⟨fun n => f - err n, fun n => ⟨?_, ?_⟩, fun l r s => ?_, ?_⟩
  · have herr : schwartzSpace d (err n) :=
      ⟨smooth_product hf.1 hF _, fun l r s _ => Decays.finite (hdec l r s) n⟩
    exact (schwartzSubmodule d).sub_mem hf herr
  · have he : IsClosedEmbedding (scaled R (a n)) :=
      (Homeomorph.smulOfNeZero (a n) (ha0 n)).isClosedEmbedding.comp (closed_pair R)
    refine HasCompactSupport.intro (he.isCompact_preimage (isCompact_closedBall (0 : A × A) 2))
      fun g hg => ?_
    have hg' : 2 < ‖scaled R (a n) g‖ := by simpa using hg
    simp only [Pi.sub_apply, err, Pi.mul_apply, factor, Function.comp_apply, h1 _ hg', one_mul,
      sub_self]
  · simp only [sub_sub_cancel]
    exact Decays.limit (hdec l r s)
  · apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (R.cartanLength ((1 : R.zeroGroup) : G)))] with n hn
    simp only [Pi.sub_apply, err, Pi.mul_apply, factor, Function.comp_apply,
      hF.2.1 _ (ha n 1 hn), zero_mul, sub_zero]

end Langlands.RealReductive
