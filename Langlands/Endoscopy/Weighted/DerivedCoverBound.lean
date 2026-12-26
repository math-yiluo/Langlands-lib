import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.GroupScheme.Torus.FiniteImage
import Langlands.GroupScheme.Lie.SplitTorusCoordinates
import Langlands.GroupScheme.Lie.SmoothIsogenyDimension
import Langlands.GroupScheme.HomImageEmbedding
import Langlands.GroupScheme.SimplyConnected.DerivedCover

/-! # Transport of the exponential bound through a derived cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G H D : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

/-- Both numerical tests persist on passing up an isogeny of smooth groups. -/
theorem WaldspurgerGroupBound.of_isogeny [Smooth G.X.hom] [Smooth H.X.hom]
    (hb : WaldspurgerGroupBound F G) {q : H ⟶ G} (hq : IsIsogeny q) :
    WaldspurgerGroupBound F H := by
  intro I hI t ht
  let K := AlgebraicClosure F
  let B := GroupScheme.baseChange (toAlgebraicClosure F)
  let S := Spec (CommRingCat.of K)
  have hq' : IsFinite (B.map q).hom.hom.left := (hq.baseChange (toAlgebraicClosure F)).1
  have hs := isSplitTorus_splitTorus (S := S) I
  have := hs.isConnectedReductive.isAffineHom
  have := hs.isConnectedReductive.smooth
  obtain ⟨T, j, r, _, hj, hr, _, hs'⟩ := hs.isTorus.exists_isogeny_finiteHomImage t ht (B.map q)
  obtain ⟨J, _, ⟨e⟩⟩ := hs' hs
  have := (isSplitTorus_splitTorus (S := S) J).isConnectedReductive.isAffineHom
  have := (hs' hs).isConnectedReductive.isAffineHom
  have := (hs' hs).isConnectedReductive.smooth
  have hcard : Nat.card I = Nat.card J := by
    rw [← splitTorus.finrank_lieKernel I K, Lie.finrank_kernel_eq_of_isogeny r hr,
      (Lie.targetEquiv e K).finrank_eq, splitTorus.finrank_lieKernel J K]
  rw [hcard, Lie.finrank_kernel_eq_of_isogeny q hq]
  exact hb J _ (hj.iso_comp e.symm)

/-- The simply connected cover of the derived group inherits the bound
    of the original connected reductive group. -/
theorem WaldspurgerGroupBound.of_derivedCover (hb : WaldspurgerGroupBound F G)
    {d : D ⟶ G} {π : H ⟶ D} (hc : IsSimplyConnectedDerivedCover d π) :
    WaldspurgerGroupBound F H := by
  have hD := hc.isSimplyConnectedCover.isSemisimple.isConnectedReductive
  have := hD.isAffineHom
  have := hD.connectedSpace
  have := hD.smooth
  have := hc.isConnectedReductive.smooth
  have := hc.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.smooth
  have := hc.isDerivedSubgroup.isRepresentedBy.1
  exact (hb.of_closedSubgroup (HomImage.isClosedSubgroup_of_mono d)).of_isogeny
    hc.isSimplyConnectedCover.isCentralIsogeny.isIsogeny

end Langlands.Endoscopy.Weighted
