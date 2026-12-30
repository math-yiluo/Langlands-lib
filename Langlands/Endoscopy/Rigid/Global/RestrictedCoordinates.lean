import Langlands.Endoscopy.Rigid.Global.ReferencePairing
import Langlands.Endoscopy.Rigid.Global.TorusCharacterDescent
import Langlands.Endoscopy.Rigid.Global.PlaceCoordinates
import Langlands.Endoscopy.Rigid.TransferFactor
import Langlands.Endoscopy.LocalDuality.TorusFundamentalProof

/-! # Restriction of plus centers in global cocharacter coordinates -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.PlusDescent

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois Multiplicative
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

section Projection

variable {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L] [IsSepClosure k L]
  {G : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G) (a : Choice k G)

theorem project_isTorusProjection [IsAffineHom G.X.hom] :
    IsTorusProjection hG a.inclusion (project L hG a) := by
  obtain ⟨g, e, he, h⟩ := ((algebraicFundamentalGroupComparison k L G hG).1 a
    (chosenChoice k G hG)).2.1
  exact ⟨g, e, he, h⟩

theorem torusFundamentalMap_eq_project (x : a.lattice L) :
    LocalDuality.torusFundamentalMap k L a.torus a.isMaximal.1 G hG a.inclusion x =
      project L hG a x := by
  have h := (LocalDuality.torusFundamental k L a.torus a.isMaximal.1).2.2 G hG a (𝟙 a.torus) x
  rw [show CommGroupScheme.groupHom (𝟙 a.torus) = 𝟙 a.torus.toGrp from rfl,
    Category.id_comp, _root_.CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

theorem project_eq_symm (x : a.lattice L) :
    project L hG a x = (changePresentation L (chosenChoice k G hG) a).symm (a.projection L x) := by
  apply (changePresentation L (chosenChoice k G hG) a).injective
  rw [LinearEquiv.apply_symm_apply]
  let b := chosenChoice k G hG
  change ((b.comparison L a).comp (a.comparison L b)) (a.projection L x) = _
  rw [(algebraicFundamentalGroupComparison k L G hG).2.2,
    (algebraicFundamentalGroupComparison k L G hG).2.1]
  rfl

end Projection

variable {F : Type} [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
  {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G) (s : Choice F G)
  {X : ReductiveObject F} (h : X.IsValid (AlgebraicClosure F)) (a : CompatibleChoices X.q)
  (v : Place F)

local notation "K" => AlgebraicClosure F
local notation "M" => AlgebraicClosure (Completion v)
local notation "hv" => completedReductivePair_valid X v h
local notation "T" => a.torusPair h
local notation "hT" => a.torusPair_valid h

theorem fundamentalCompletion_project (x : s.lattice K) :
    fundamentalCompletion ιF v s hG (project K hG s x) =
      project M (connectedReductiveFieldExtensionStatement F (Completion v) G hG)
        (completedChoice v s) (completionLattice ιF v s.isMaximal.1 x) := by
  rw [project_eq_symm, fundamentalCompletion, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, completionAtChoice_projection]
  rfl

/-- Restriction of a local plus point to the completed maximal torus pair. -/
def restrictAtPlace : ReductiveDualPlus hv →* TorusDualPlus («K» := M) (completedPair T v) :=
  torusRestriction ((hT).local v) hv (i := atCompletion v a.source.inclusion)
    (j := atCompletion v a.target.inclusion) (square_atCompletion a.comm.symm v)

theorem restrictAtPlace_apply (t : ReductiveDualPlus hv)
    (x : (completedChoice v a.target).lattice M) :
    restrictAtPlace h a v t (ofAdd (YbarPlus.mk (completedPair T v).q x)) =
      t (ofAdd ((augmentationImageRed hv).mkQ
        (project M (hv).reductive_bar (completedChoice v a.target) x))) := by
  rw [← torusFundamentalMap_eq_project]
  rfl

theorem restrictAtPlace_transported [IsAffineHom (completedReductivePair X v).Gbar.X.hom]
    (t : ReductiveDualPlus hv) :
    IsTransportedRefinement hv t (completedPair T v) (atCompletion v a.target.inclusion)
      (restrictAtPlace h a v t) :=
  ⟨project M (hv).reductive_bar (completedChoice v a.target),
    project_isTorusProjection M (hv).reductive_bar (completedChoice v a.target),
    restrictAtPlace_apply h a v t⟩

theorem restrictAtPlace_coordinates (t : ReductiveDualPlus hv) :
    torusPlaceCoordinates ιF hT v (restrictAtPlace h a v t) = placeCoordinates ιF h a v t := by
  apply MonoidHom.ext
  intro m
  have he := restrictAtPlace_apply h a v t (completionLattice ιF v a.target.isMaximal.1 m.toAdd)
  exact he.trans (congrArg (fun y => t (ofAdd ((augmentationImageRed hv).mkQ y)))
    (fundamentalCompletion_project ιF h.reductive_bar a.target v m.toAdd).symm)

end Langlands.Endoscopy.Rigid.Global.PlusDescent
