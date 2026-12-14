import Langlands.Representation.RealReductive.CompactCartanIntegralCoverStatement
import Langlands.Representation.RealReductive.AdjointSpinCoverProof
import Langlands.Representation.RealReductive.CompactCartanCoverExistenceProof
import Langlands.Representation.RealReductive.CompactCartanCoverParameter
import Langlands.Representation.RealReductive.CompactCentreDiscreteSeriesParameters
import Langlands.Representation.RealReductive.CompactCartanRootNegationProof
import Langlands.Representation.RealReductive.CompactCartanCharacterDataProof

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- A single connected linear cover makes all the required compact Cartan half sums integral. -/
theorem compactCartanIntegralCover
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : CompactCartanIntegralCoverStatement R := by
  intro hG t ht
  obtain ⟨B, rB, aB, fB, tB, mB, H, gH, tH, topH, S, p, j, hH, hp, hK, -, hj⟩ :=
    adjointSpinCover R hG
  obtain ⟨s, e, hs, he⟩ := compactCartanCoverExistence R S p hp hK t ht
  refine ⟨B, rB, aB, fB, tB, mB, H, gH, tH, topH, S, s, p, e, hH, hs, he, ?_⟩
  intro lam hl hr
  obtain ⟨hl', hr'⟩ := he.pullback_parameter ht hs hl hr
  refine ⟨hl', hr', ?_⟩
  rw [he.rho_positiveRootsOfForm ht hs lam]
  apply adjointSpinRho R S t s p e j ht hs he hj
  obtain ⟨Δ, hΔ, hdom, -⟩ := hl
  rwa [← R.positiveSystem_eq_positiveRootsOfForm ht (compactCartanCharacterData R)
    (compactCartanRootNegation R) hr hΔ hdom]

end Langlands.RealReductive
