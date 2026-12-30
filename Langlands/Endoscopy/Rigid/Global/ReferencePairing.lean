import Langlands.Endoscopy.Rigid.Global.CoverTori
import Langlands.Endoscopy.Rigid.Global.ConjugateLift
import Langlands.Endoscopy.Rigid.Global.TorusRestriction
import Langlands.Endoscopy.Rigid.Global.TorusDiagonal

/-! # The rigid pairing contribution at a rational reference pair -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.CoverDiagram

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois Multiplicative
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (B : CoverDiagram G) (s : Choice F G) {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  {E : PExtension ιF} {W : LocalExtensions F} (hW : W.IsCanonical)
  (L : ∀ w, LocalizingMap w E (W w)) (v : Place F)

local notation "K" => AlgebraicClosure F
local notation "M" => AlgebraicClosure (Completion v)
local notation "T" => B.scTorusPair s
local notation "U" => B.groupTorusPair s
local notation "hT" => B.scTorusPair_valid s
local notation "hU" => B.groupTorusPair_valid s
local notation "i" => Choice.scInclusion (B.withCover s)
local notation "j" => Choice.inclusion (CompatibleChoices.target (B.scTori s))
local notation "f" => Choice.scToTorus (B.withCover s)
local notation "b" => B.quotientTorusMap s

omit [NumberField F] in
theorem scTorus_comp : (T).z ≫ i = B.scCenter :=
  (B.scTori s).centerInTorus_comp (B.scPair_valid K)

theorem scTorus_local_square :
    CommGroupScheme.groupHom (completedPair T v).q ≫ atCompletion v j =
      atCompletion v i ≫ (completedReductivePair B.scPair v).q :=
  square_atCompletion (B.scTori s).comm.symm v

theorem local_quotientTorusMap_comp :
    (completedPair T v).q ≫ completionMap v b = completionMap v f ≫ (completedPair U v).q := by
  change completionMap v (T).q ≫ completionMap v b = completionMap v f ≫ completionMap v (U).q
  unfold completionMap
  rw [← Functor.map_comp, ← Functor.map_comp, B.quotientTorusMap_comp]

/-- Restrict the central correction to the completed preimage torus. -/
def scRestriction : B.ScPlusAt v →* TorusDualPlus («K» := M) (completedPair T v) :=
  torusRestriction ((hT).local v) (completedReductivePair_valid B.scPair v (B.scPair_valid K))
    («i» := atCompletion v i) («j» := atCompletion v j) (B.scTorus_local_square s v)

/-- The class on the original torus obtained from the covering torus at the place. -/
def projectedClass (x : SchemeRigidH1 (T).z E) : Rigid.SchemeRigidH1 (W v) (atCompletion v (U).z) :=
  Rigid.schemeMap (W v) (atCompletion v (T).z) (atCompletion v (U).z)
    (CommGroupScheme.groupHom (completionMap v f)) (atCompletion v B.centerMap)
    (square_atCompletion (B.torus_square s) v) (schemeLocalization (T).z (L v) x)

/-- Compare characters on the quotient cocharacters of the covering torus. -/
def PullbackIdentity (ιF : PlaceEmbeddings F K) (r : TorusDualPlus («K» := K) T)
    (y : B.ScPlusAt v) (t : TorusDualPlus («K» := M) (completedPair U v)) : Prop :=
  ∀ w : Ylat (Completion v) M (completedPair T v).Sbar,
    (torusDiagonal ιF hT v r * B.scRestriction s v y)
      (ofAdd (YbarPlus.mk (completedPair T v).q w)) =
    t (ofAdd (YbarPlus.mk (completedPair U v).q (latticeMap (completionMap v b) w)))

/-- Test the pullback on global geometric cocharacters, using the fixed
embedding of the algebraic closure into the closure at the place. -/
theorem pullbackIdentity_iff (ιF : PlaceEmbeddings F K) (r : TorusDualPlus («K» := K) T)
    (y : B.ScPlusAt v) (t : TorusDualPlus («K» := M) (completedPair U v)) :
    B.PullbackIdentity s v ιF r y t ↔ ∀ w : Ylat F K (T).Sbar,
      r (ofAdd (YbarPlus.mk (T).q w)) *
        B.scRestriction s v y (ofAdd (YbarPlus.mk (completedPair T v).q
          (completionLattice ιF v (hT).global.isTorus_bar w))) =
      t (ofAdd (YbarPlus.mk (completedPair U v).q
        (completionLattice ιF v (hU).global.isTorus_bar (latticeMap b w)))) := by
  unfold PullbackIdentity
  erw [(completionLattice ιF v (hT).global.isTorus_bar).surjective.forall]
  apply forall_congr'
  intro w
  rw [MonoidHom.mul_apply, completionLattice_map ιF v b (hT).global.isTorus_bar
    (hU).global.isTorus_bar]
  unfold YbarPlus.mk
  rw [torusDiagonal_mk]

variable {B s} {z : RigidCocycle E _ (pointSubgroup (AlgebraicClosure F) B.scCenter)}
  {g : B.sc.affinePoints (CommAlgCat.of F (AlgebraicClosure F))}
  {x : RigidCocycle E _ (pointSubgroup (AlgebraicClosure F) (B.scTorusPair s).z)}
  (hx : IsConjugateLift (B.withCover s).scInclusion z g x)
  (r : TorusDualPlus («K» := AlgebraicClosure F) (B.scTorusPair s))

include hx in
theorem reference_pairing (y : B.ScPlusAt v) (t : TorusDualPlus («K» := M) (completedPair U v))
    (ht : B.PullbackIdentity s v ιF r y t) :
    B.correction hW L z v y *
      (torusPlacePairing hW hU v (B.projectedClass s L v (RigidH1.mk E x)) t)⁻¹ =
      (torusPlacePairing hW hT v (schemeLocalization (T).z (L v) (RigidH1.mk E x))
        (torusDiagonal ιF hT v r))⁻¹ := by
  unfold correction
  rw [← hx.map_localization (L v) (B.scTorus_comp s)]
  exact corrected_pairing ((hT).local v) (completedReductivePair_valid B.scPair v (B.scPair_valid K))
    («i» := atCompletion v i) («j» := atCompletion v j) (B.scTorus_local_square s v)
    (localReductiveFamily_spec hW v) (atCompletion v (𝟙 (T).Z))
    (square_atCompletion ((B.scTorus_comp s).trans (Category.id_comp B.scCenter).symm) v)
    (localTorusFamily_spec hW v) ((hU).local v) (completionMap v f) (completionMap v b)
    (atCompletion v B.centerMap) (square_atCompletion (B.torus_square s) v)
    (B.local_quotientTorusMap_comp s v) (schemeLocalization (T).z (L v) (RigidH1.mk E x))
    (torusDiagonal ιF hT v r) y t ht

variable {I : TorusFamily E} (hi : I.Localizes)

include hx hi in
/-- The corrected pairing contribution has finite support and product one. -/
theorem reference_pairing_product (y : ∀ w, B.ScPlusAt w)
    (t : ∀ w, TorusDualPlus («K» := AlgebraicClosure (Completion w)) (completedPair U w))
    (ht : ∀ w, B.PullbackIdentity s w ιF r (y w) (t w)) :
    let d := fun w => B.correction hW L z w (y w) *
      (torusPlacePairing hW hU w (B.projectedClass s L w (RigidH1.mk E x)) (t w))⁻¹
    (Function.mulSupport d).Finite ∧ (∏ᶠ w, d w) = 1 := by
  dsimp only
  simp only [reference_pairing hW L _ hx r _ _ (ht _)]
  constructor
  · refine (hi.pairing_finite hW hT L (RigidH1.mk E x)
      (fun w => torusDiagonal ιF hT w r)).subset ?_
    intro w hw he
    exact hw ((congrArg Inv.inv he).trans inv_one)
  · rw [finprod_inv_distrib, hi.pairing_product hW hT L (RigidH1.mk E x) r, inv_one]

end Langlands.Endoscopy.Rigid.Global.CoverDiagram
