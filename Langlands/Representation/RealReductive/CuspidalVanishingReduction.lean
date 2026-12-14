import Langlands.Representation.RealReductive.CuspidalVanishingReductionStatement
import Langlands.Representation.RealReductive.CuspidalTranslation
import Langlands.Representation.RealReductive.IdentityComponentSchwartz
import Langlands.Representation.RealReductive.ConnectedInnerType

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- Reduction of cusp vanishing to the connected split orbital evaluation theorem. -/
theorem cuspidalVanishingReduction
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : CuspidalVanishingReductionStatement R := by
  intro hEval hI _ hnc f hf
  apply hf.eq_zero_of_vanish_one hI
  intro F hF
  let : ConnectedSpace (Subgroup.connectedComponentOfOne G) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hS := R.identityComponent.isInnerType_of_connectedSpace
  have h := hF.identityComponent hI
  obtain ⟨d, hd⟩ := h.2.1
  refine hEval hS h.1 inferInstance ?_ d _ hd (h.hasVanishingSplitOrbitalIntegrals hS)
  rintro ⟨t, ht⟩
  exact hnc ⟨_, R.isCompactCartan_identityComponentSubalgebra t ht⟩

end Langlands.RealReductive
