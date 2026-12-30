import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallCount
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergMixed

/-! # The real dimension of a multipliable wall -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open Langlands.LocalFactor.Archimedean RealSwapGamma Module
open scoped NNReal

namespace SmoothModel
open Wall WeylLift WeylLift.CompactLabel

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart}
  {M : RootBases S} {a : WeylLift S P} {b : WeylLift S Q}
  {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup} {D : WallSpectrum}

theorem Wall.HeisenbergRootData.coordinates (c : HeisenbergRootData w M a b σ D H) :
    D.coordinates = finrank ℝ w.reverseSpace := by
  rw [c.spectrum, c.lower.dimension]
  rfl

namespace RootSpectrum

variable {E : RootSpectrum S} {δ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}

theorem MixedRootsWithHeisenberg.counts (h : E.MixedRootsWithHeisenberg M δ) : E.CountsWalls := by
  intro X Y α ha hw he
  rcases h X Y α ha hw he with h | h | h <;> exact h.some.coordinates

end RootSpectrum
end SmoothModel
end Langlands.Endoscopy.GenericIntertwining
