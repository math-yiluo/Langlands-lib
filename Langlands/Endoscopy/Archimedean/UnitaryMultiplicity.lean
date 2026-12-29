import Langlands.Endoscopy.Archimedean.OmegaRepresentation
import Langlands.Representation.RealReductive.GlobalCharacterStatement

/-! # A uniform multiplicity bound for finite-length unitary representations -/

open Langlands.RealReductive Langlands.Archimedean

namespace Langlands.Endoscopy.Archimedean

universe d u w

/-- A single constant bounds the multiplicities of all irreducible compact
types by their dimensions times this constant. -/
def UnitaryMultiplicityStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
    (V : HilbertRepresentation.{u,w} G), V.IsUnitary →
    IsAdmissibleLC V.action R.maximalCompact →
    (GKModule.ofRepresentation V.toFrechet (harishChandraKAction R _)
      (harishChandraLieAction R _) (isHarishChandraModuleOf_harishChandra R _)).HasFiniteLength →
    ∃ C, HasKTypeMultiplicityBound R V C

end Langlands.Endoscopy.Archimedean
