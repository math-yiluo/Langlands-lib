import Langlands.Representation.RealReductive.CompactKTypeWeylNumeratorStatement
import Langlands.Representation.RealReductive.CompactNumeratorCharacter

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive
open RealReductiveGroup FormalCharacter
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- The finite Weyl character formula for differentiable irreducible compact types. -/
theorem compactKTypeWeylNumerator
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : CompactKTypeWeylNumeratorStatement.{u,v,w} R := by
  intro hG 𝔱 ht Δ hd V _ _ _ _ σ d hσ hirr
  have hi := hσ.irreducible_lie ht hirr
  obtain ⟨I, inst, b, wt, hb⟩ := R.exists_compactNumerator_basis ht hd hi
  let f := denom (R.compactPositiveRootsFinset ht hd) * charSum wt
  refine ⟨f.coeff, ?_, ?_, ?_, ?_, R.compactNumerator_trace ht hd b wt hb hσ⟩
  · exact f.coeff.support.finite_toSet.subset fun _ h => Finsupp.mem_support_iff.mpr h
  · intro ν hn
    by_contra h
    apply hn
    refine R.compactNumerator_integral ht hd (charSum wt) ?_ ν h
    intro μ hμ
    apply hσ.isAnalyticallyIntegral_of_weight ht
    intro he
    rw [R.compactNumerator_coeff ht b wt hb, he, finrank_bot, Nat.cast_zero] at hμ
    exact hμ rfl
  · exact fun _ hν => R.compactNumerator_dominant ht hd b wt hb hσ hi hν
  · intro α ha ν _
    refine R.compactNumerator_reflect ht hd ha (charSum wt) ?_ ν
    intro μ
    rw [R.compactNumerator_coeff ht b wt hb, R.compactNumerator_coeff ht b wt hb,
      R.finrank_compactCartanKWeightSpace_reflect ht hσ ha.1.2]

end Langlands.RealReductive
