import Langlands.Endoscopy.Weighted.LiePinnedCoverLevi
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.CentralIsogeny.TorusRestriction
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # The pinned torus map from a Levi in a semisimple cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {M N : DiagramPinned F K}

/-- A closed subgroup in a semisimple group mapping by central isogeny
    to the adjoint ambient group, with the corresponding pinned torus map. -/
structure LiePinnedCover (M N : DiagramPinned F K) where
  ambient : GroupScheme (Spec (CommRingCat.of F))
  semisimple : IsSemisimple ambient
  i : M.group ⟶ ambient
  closed : IsClosedSubgroup i
  π : ambient ⟶ N.group
  isogeny : IsCentralIsogeny π
  adjoint : IsAdjoint N.group
  torus : M.pin.torus ⟶ N.pin.torus
  square : M.pin.toSplitPinning.inclusion ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map (i ≫ π) =
    CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map torus) ≫
      N.pin.toSplitPinning.inclusion
  simple : M.datum.base.support ↪ N.datum.base.support
  restrict : ∀ j, (CommGroupScheme.baseChange (algebraBaseMap F K)).map torus ≫
    N.datum.datum.root (simple j) = M.datum.datum.root j
  stable : ∀ (τ : K ≃ₐ[F] K) j, ∃ k,
    characterLattice.galoisRepresentation F K N.pin.torus τ (N.datum.datum.root (simple j)) =
      N.datum.datum.root (simple k)

namespace LiePinnedCover

variable (P : LiePinnedCover M N)

/-- The torus map detects the entire cocharacter lattice including the centre. -/
theorem injective : Function.Injective (fun y : M.datum.Y =>
    y ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map P.torus) := by
  let b := algebraBaseMap F K
  refine (P.isogeny.baseChange b).cocharacterMapInt_injective_of_square
    (M.pin.isMaximalTorus.2.1.comp (P.closed.baseChange b)) N.pin.isMaximalTorus.2.1
    ((CommGroupScheme.baseChange b).map P.torus) ?_
  refine (Category.assoc ((GroupScheme.baseChange b).map M.pin.inclusion)
    ((GroupScheme.baseChange b).map P.i) ((GroupScheme.baseChange b).map P.π)).trans ?_
  exact (congrArg (fun f => (GroupScheme.baseChange b).map M.pin.inclusion ≫ f)
    ((GroupScheme.baseChange b).map_comp P.i P.π).symm).trans P.square

/-- Use the simple roots of the Levi and the full covering torus. -/
def levi : LiePinnedCoverLevi M N where
  adjoint := P.adjoint
  torus := P.torus
  source := .inr P.injective
  simple := P.simple
  restrict := P.restrict
  stable := P.stable

end LiePinnedCover
end Langlands.Endoscopy.Weighted
