import Langlands.Endoscopy.Rigid.Global.ReferenceLocalization
import Langlands.Endoscopy.Rigid.Global.TorusCharacterDescent
import Langlands.Endoscopy.Rigid.QuotientTorusPairing

/-! # Removing the local central correction on the covering torus -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois Multiplicative
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

section Pull

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {X Y : TorusObject k}
  (f : X.S ⟶ Y.S) (b : X.Sbar ⟶ Y.Sbar) (h : X.q ≫ b = f ≫ Y.q)

/-- Dual map of plus tori for a commuting square of torus quotients. -/
def torusPlusPull : TorusDualPlus (K := L) Y →* TorusDualPlus (K := L) X where
  toFun t := t.comp ((augmentationImage X.q).mapQ (augmentationImage Y.q) (latticeMap b)
    (fun _ hx => latticeMap_mem_augmentationImage_of_comm f b h hx)).toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

theorem torusPlusPull_apply (t : TorusDualPlus (K := L) Y) (x : Ylat k L X.Sbar) :
    torusPlusPull f b h t (ofAdd (YbarPlus.mk X.q x)) =
      t (ofAdd (YbarPlus.mk Y.q (latticeMap b x))) := rfl

end Pull

namespace CoverDiagram

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (B : CoverDiagram G) (s : Choice F G) (ιF : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F)

local notation "K" => AlgebraicClosure F
local notation "M" => AlgebraicClosure (Completion v)
local notation "T" => B.scTorusPair s
local notation "U" => B.groupTorusPair s
local notation "hT" => B.scTorusPair_valid s
local notation "hU" => B.groupTorusPair_valid s
local notation "f" => Choice.scToTorus (B.withCover s)
local notation "b" => B.quotientTorusMap s

/-- Pull the transported refined point back to the covering torus and divide
by the restriction of the central factor. -/
def correctedPoint (y : B.ScPlusAt v) (t : TorusDualPlus («K» := M) (completedPair U v)) :
    TorusDualPlus («K» := M) (completedPair T v) :=
  torusPlusPull (X := completedPair T v) (Y := completedPair U v) (L := M)
    (completionMap v f) (completionMap v b) (B.local_quotientTorusMap_comp s v) t /
      B.scRestriction s v y

theorem correctedPoint_coordinates (y : B.ScPlusAt v)
    (t : TorusDualPlus («K» := M) (completedPair U v)) (x : Ylat F K (T).Sbar) :
    torusPlaceCoordinates ιF hT v (B.correctedPoint s v y t) (ofAdd x) =
      torusPlaceCoordinates ιF hU v t (ofAdd (latticeMap b x)) /
        torusPlaceCoordinates ιF hT v (B.scRestriction s v y) (ofAdd x) := by
  rw [torusPlaceCoordinates_apply, torusPlaceCoordinates_apply, torusPlaceCoordinates_apply,
    correctedPoint, MonoidHom.div_apply, torusPlusPull_apply,
    completionLattice_map ιF v b (hT).global.isTorus_bar (hU).global.isTorus_bar]
  rfl

theorem pullbackIdentity_iff_correctedPoint (r : TorusDualPlus («K» := K) T)
    (y : B.ScPlusAt v) (t : TorusDualPlus («K» := M) (completedPair U v)) :
    B.PullbackIdentity s v ιF r y t ↔ torusDiagonal ιF hT v r = B.correctedPoint s v y t := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro m
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ m.toAdd
    change torusDiagonal ιF hT v r (ofAdd m.toAdd) = B.correctedPoint s v y t (ofAdd m.toAdd)
    rw [← hx, correctedPoint, MonoidHom.div_apply, div_eq_mul_inv]
    exact (mul_inv_cancel_right _ _).symm.trans (congrArg (· * _) (h x))
  · intro h x
    rw [h, correctedPoint, MonoidHom.mul_apply, MonoidHom.div_apply,
      div_eq_mul_inv, inv_mul_cancel_right]
    rfl

variable {B s ιF} {H : GroupScheme (Spec (CommRingCat.of F))}
  {ψ : LocalGroupIso G H (pointTest F (AlgebraicClosure F))}
  {hH : IsConnectedReductive H} {hψ : IsGeometricInner ψ}
  {E : PExtension ιF} {W : LocalExtensions F} {c : B.Family hH hψ E W}
  {δ : RationalPoint (AlgebraicClosure F) G} {δ' : RationalPoint (AlgebraicClosure F) H}
  (d : ReferenceLift c s δ δ') (hW : W.IsCanonical)

/-- The correction times the inverse pairing at the rational reference pair. -/
def ReferenceLift.pairingTerm (y : B.ScPlusAt v)
    (t : TorusDualPlus («K» := M) (completedPair U v)) : ℂˣ :=
  B.correction hW c.maps c.lift.val v y *
    (torusPlacePairing hW hU v (B.projectedClass s c.maps v (RigidH1.mk E d.cocycle)) t)⁻¹

theorem ReferenceLift.pairingTerm_eq (y : B.ScPlusAt v)
    (t : TorusDualPlus («K» := M) (completedPair U v)) :
    d.pairingTerm v hW y t =
      (torusPlacePairing hW hT v (schemeLocalization (T).z (c.maps v) (RigidH1.mk E d.cocycle))
        (B.correctedPoint s v y t))⁻¹ := by
  unfold pairingTerm correction
  rw [← d.lift.map_localization (c.maps v) (B.scTorus_comp s)]
  apply corrected_pairing ((hT).local v) (completedReductivePair_valid B.scPair v (B.scPair_valid K))
    (i := atCompletion v (B.withCover s).scInclusion)
    (j := atCompletion v (B.scTori s).target.inclusion) (B.scTorus_local_square s v)
    (localReductiveFamily_spec hW v) (atCompletion v (𝟙 (T).Z))
    (square_atCompletion ((B.scTorus_comp s).trans (Category.id_comp B.scCenter).symm) v)
    (localTorusFamily_spec hW v) ((hU).local v) (completionMap v f) (completionMap v b)
    (atCompletion v B.centerMap) (square_atCompletion (B.torus_square s) v)
    (B.local_quotientTorusMap_comp s v) (schemeLocalization (T).z (c.maps v) (RigidH1.mk E d.cocycle))
    (B.correctedPoint s v y t) y t
  intro x
  change (B.correctedPoint s v y t * B.scRestriction s v y) _ = _
  rw [correctedPoint, MonoidHom.mul_apply, MonoidHom.div_apply, div_eq_mul_inv, inv_mul_cancel_right]
  rfl

theorem ReferenceLift.pairingTerm_congr (y y' : B.ScPlusAt v)
    (t t' : TorusDualPlus («K» := M) (completedPair U v))
    (he : torusPlaceCoordinates ιF hT v (B.correctedPoint s v y t) =
      torusPlaceCoordinates ιF hT v (B.correctedPoint s v y' t')) :
    d.pairingTerm v hW y t = d.pairingTerm v hW y' t' := by
  rw [pairingTerm_eq, pairingTerm_eq, torusPlaceCoordinates_injective ιF hT v he]

variable {I : TorusFamily E} (hi : I.Localizes) (hι : CoversQuotients ιF)

include hi hι in
/-- A common geometric character after correction suffices for cancellation. -/
theorem ReferenceLift.pairingTerm_product (y : ∀ w, B.ScPlusAt w)
    (t : ∀ w, TorusDualPlus («K» := AlgebraicClosure (Completion w)) (completedPair U w))
    (ht : ∃ χ, ∀ w, torusPlaceCoordinates ιF hT w (B.correctedPoint s w (y w) (t w)) = χ) :
    let a := fun w => d.pairingTerm w hW (y w) (t w)
    (Function.mulSupport a).Finite ∧ (∏ᶠ w, a w) = 1 := by
  obtain ⟨r, hr⟩ := (torusDiagonal_iff hι hT _).mpr ht
  exact reference_pairing_product hW c.maps d.lift r hi y t fun w =>
    (B.pullbackIdentity_iff_correctedPoint s ιF w r (y w) (t w)).mpr (hr w)

end CoverDiagram
end Langlands.Endoscopy.Rigid.Global
