import Langlands.Endoscopy.TwistedTransferFactor.DualChart

/-! # The norm on centres from pullback of roots -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} (N : NormChart α θ)

/-- The two possible forms of the pullback in KS (1.3.9) and (3.3.3). -/
def HasOrbitPullbacks : Prop :=
  ∀ j : N.Q.rootIndex, ∃ i : N.P.rootIndex,
    N.ξ ≫ N.Q.rootDatum.root j = orbitRoot N i ∨
    N.ξ ≫ N.Q.rootDatum.root j = orbitRoot N i + orbitRoot N i

/-- Integral containment of the endoscopic root lattice under pullback. -/
def PullsRootLattice : Prop :=
  ∀ χ ∈ roots N.Q.inclusion, N.ξ ≫ χ ∈ AddSubgroup.closure (roots N.P.inclusion)

/-- On the pinned torus the central map agrees with the given quotient. -/
def IsCentralNorm (c : Subgroup.center (rationalPoints G) →*
    Subgroup.center (rationalPoints H)) : Prop :=
  ∀ t (ht : N.sourceT t ∈ Subgroup.center (rationalPoints G)),
    (c ⟨N.sourceT t, ht⟩).val = N.targetT (N.ξPoints t)

/-- Orbit pullbacks imply root lattice containment. The latter suffices for
existence and uniqueness of the induced map on geometric centres. -/
def CentralNormStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsSepClosed K] {G H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} (N : NormChart α θ),
    (HasOrbitPullbacks N → PullsRootLattice N) ∧
    (PullsRootLattice N → ∃! c, IsCentralNorm N c)

end Langlands.Endoscopy.TwistedTransferFactor
