import Langlands.Representation.Aubert.Twisted.TerminalFunctor
import Langlands.Representation.Category.Twist

/-! # Commutation of the signed terminal functor with the component character -/

noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Aubert.Twisted.IndexTwo
open CategoryTheory Langlands.Aubert.General

universe i g r s t
variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G} (D : IndexTwo H)

local notation "res" => SmoothRep.restrictSubgroup H
local notation "restr" => SmoothRep.restrictSubgroupFunctor H

omit [TopologicalSpace G] in
/-- The quadratic character has the prescribed kernel. -/
theorem character_ker : D.character.ker = H := by
  ext x
  change D.character x = 1 ↔ x ∈ H
  refine ⟨fun h => ?_, D.character_of_mem⟩
  by_contra h'
  have e := congrArg (fun z : ℂˣ => (z : ℂ)) ((D.character_of_not_mem h').symm.trans h)
  norm_num at e

theorem open_character (h : IsOpen (H : Set G)) : IsOpen (D.character.ker : Set G) := by
  rwa [D.character_ker]

/-- Lift an isomorphism on the subgroup when the outside actions agree. -/
def liftIso {A B : SmoothRep.{0,g,r} ℂ G} (e : res A ≅ res B)
    (he : ∀ x : A, SmoothRep.hom e.hom (A.representation D.ε x) =
      B.representation D.ε (SmoothRep.hom e.hom x)) : A ≅ B :=
  SmoothRep.mkIso {
    toIntertwiningMap := ⟨(SmoothRep.hom e.hom).toLinearMap, fun g => LinearMap.ext
      (D.intertwines_of_component (ρ := A.representation) (σ := B.representation)
        (SmoothRep.hom e.hom).toLinearMap
        (fun h => Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom e.hom) h) he g)⟩
    invFun := (SmoothRep.equivOfIso e).symm
    left_inv := (SmoothRep.equivOfIso e).left_inv
    right_inv := (SmoothRep.equivOfIso e).right_inv }

/-- The lift of a natural isomorphism is natural on full-group morphisms. -/
def liftNatIso {J : Type s} [Category.{t} J] {F F' : J ⥤ SmoothRep.{0,g,r} ℂ G}
    (e : F ⋙ restr ≅ F' ⋙ restr)
    (he : ∀ (A : J) (x : F.obj A), SmoothRep.hom (e.app A).hom ((F.obj A).representation D.ε x) =
      (F'.obj A).representation D.ε (SmoothRep.hom (e.app A).hom x)) : F ≅ F' := by
  refine NatIso.ofComponents (fun A => D.liftIso (A := F.obj A) (B := F'.obj A) (e.app A) (he A)) ?_
  intro A B f
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  exact congrArg (fun a : (res (F.obj A)) ⟶ (res (F'.obj B)) => SmoothRep.hom a x)
    (e.hom.naturality f)

variable (h : IsOpen (H : Set G))

/-- Twist by the quotient character of the open subgroup. -/
abbrev quotientTwist : SmoothRep.{0,g,r} ℂ G ⥤ SmoothRep.{0,g,r} ℂ G :=
  SmoothRep.twistFunctor D.character (D.open_character h)

theorem twist_epsilon (A : SmoothRep.{0,g,r} ℂ G) (x : A) :
    ((D.quotientTwist h).obj A).representation D.ε x = -(A.representation D.ε x) := by
  change (D.character D.ε : ℂ) • A.representation D.ε x = _
  rw [D.character_of_not_mem D.not_mem, Units.val_neg, Units.val_one, neg_one_smul]

private theorem twist_mem (A : SmoothRep.{0,g,r} ℂ G) (a : H) (x : A) :
    ((D.quotientTwist h).obj A).representation a x = A.representation a x := by
  change (D.character a : ℂ) • A.representation a x = _
  rw [D.character_of_mem a.property, Units.val_one, one_smul]

/-- Restriction forgets a twist by the quotient character, by the identity on vectors. -/
def twistRestriction : D.quotientTwist.{g,r} h ⋙ restr ≅ restr :=
  NatIso.ofComponents (fun A => {
    hom := SmoothRep.ofHom ⟨LinearMap.id, fun a => LinearMap.ext (D.twist_mem h A a)⟩
    inv := SmoothRep.ofHom ⟨LinearMap.id, fun a => LinearMap.ext fun x => (D.twist_mem h A a x).symm⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }) (fun _ => rfl)

namespace TerminalData
variable [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [Fintype ι] [LinearOrder ι]
    {D : IndexTwo H} (C : TerminalData D ι) (k : ℕ)

theorem full_epsilon (A : SmoothRep.{0,g,max g r} ℂ G) (x : (C.fullFunctor k).obj A) :
    ((C.fullFunctor k).obj A).representation D.ε x = C.outside k A x :=
  terminalExtension_epsilon D C.dec C.closed C.unimod C.anti C.mono C.action C.conj C.square
    (res A) (A.representation D.ε) (C.component A) (D.epsilon_epsilon A.representation) k x

local notation "W" => D.quotientTwist C.isOpen

/-- The commutation isomorphism on restriction, obtained from the connected functor. -/
def twistRestricted : (W ⋙ (C.fullFunctor.{i,g,r} k)) ⋙ restr ≅ ((C.fullFunctor.{i,g,r} k) ⋙ W) ⋙ restr :=
  Functor.isoWhiskerLeft W (C.restriction.{i,g,r} k) ≪≫
    Functor.isoWhiskerRight (D.twistRestriction C.isOpen) (C.connected.{i,g,r} k) ≪≫
    (C.restriction.{i,g,r} k).symm ≪≫
    Functor.isoWhiskerLeft (C.fullFunctor.{i,g,r} k) (D.twistRestriction C.isOpen).symm

/-- The signed terminal quotient commutes with the quotient twist in every degree. -/
def twistIso : W ⋙ (C.fullFunctor.{i,g,r} k) ≅ (C.fullFunctor.{i,g,r} k) ⋙ W := by
  refine D.liftNatIso (F := W ⋙ (C.fullFunctor.{i,g,r} k)) (F' := (C.fullFunctor.{i,g,r} k) ⋙ W) (C.twistRestricted.{i,g,r} k) ?_
  intro A x
  let f : res ((W).obj A) ⟶ res A := ((D.twistRestriction C.isOpen).app A).hom
  have hc := C.map_component.{i,g,r} k (A := (W).obj A) (B := A) (-f) f (by
    intro y
    change ((W).obj A).representation D.ε y = A.representation D.ε (-y)
    rw [D.twist_epsilon]
    exact (map_neg (A.representation D.ε) (show A from y)).symm)
  rw [Functor.map_neg] at hc
  let a := SmoothRep.hom ((C.connected.{i,g,r} k).map f)
  change a (((C.fullFunctor.{i,g,r} k).obj ((W).obj A)).representation D.ε x) = ((W).obj ((C.fullFunctor.{i,g,r} k).obj A)).representation D.ε (a x)
  rw [D.twist_epsilon, C.full_epsilon, C.full_epsilon]
  have hcx := hc x
  change a (C.outside k ((W).obj A) x) = C.outside k A (-(a x)) at hcx
  rwa [map_neg] at hcx

end TerminalData
end Langlands.Aubert.Twisted.IndexTwo
