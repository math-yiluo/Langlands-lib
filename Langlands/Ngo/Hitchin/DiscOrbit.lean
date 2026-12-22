import Langlands.Ngo.Hitchin.DiscTransport
import Langlands.Ngo.Hitchin.DiscProduct
import Langlands.Ngo.Hitchin.TwistEquivalence

/-! # Open orbits and the fibres of the gluing and twisting functor -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

section
variable {U T Y Z : Type (u+1)} [Category.{u} U] [Category.{u} T]
  [Category.{u} Y] [Category.{u} Z]

/-- Restriction of translations and the fully faithful orbit of the reference
object on the complement. No extension of objects of the open is required. -/
structure OpenOrbit (r : T ⥤ U) (P : T) (j : Y ⥤ Z) (I : Y) (F : Y → (T ≌ T)) where
  translate : Y → (U ≌ U)
  restrictIso : ∀ R, (F R).functor ⋙ r ≅ r ⋙ (translate R).functor
  orbit : Z ⥤ U
  fullyFaithful : orbit.FullyFaithful
  orbitIso : ∀ R, (translate R).functor.obj (r.obj P) ≅ orbit.obj (j.obj R)
  unitIso : orbit.obj (j.obj I) ≅ r.obj P

namespace OpenOrbit

variable {ι₀ : Type u} {V W : ι₀ → Type (u+1)}
  [∀ i, Category.{u} (V i)] [∀ i, Category.{u} (W i)]
  {L : ∀ i, U ⥤ W i} {D : ∀ i, V i ⥤ W i}
  (e : T ≌ DiscFrames.Patches L D) {P : T} {j : Y ⥤ Z} {I : Y} {F : Y → (T ≌ T)}
  (O : OpenOrbit (onOpen e) P j I F) (R : Y) (M N : factors e P)

/-- Restriction of a translated glued object is given by the open orbit. -/
def imageIso : (onOpen e).obj ((F R).functor.obj ((glue e P).obj M)) ≅ O.orbit.obj (j.obj R) :=
  (O.restrictIso R).app _ ≪≫ (O.translate R).functor.mapIso (DiscFrames.glueFrame e M) ≪≫
    O.orbitIso R

/-- A trivialization of the translating object is exactly an identification of
its translate with the reference on the complement. -/
def frameEquiv : (j.obj R ⟶ j.obj I) ≃
    ((onOpen e).obj ((F R).functor.obj ((glue e P).obj M)) ⟶ (onOpen e).obj P) :=
  O.fullyFaithful.homEquiv.trans (Iso.homCongr (imageIso e O R M).symm O.unitIso)

variable [IsGroupoid U]

/-- Translate the modification by the global object with the specified open frame. -/
def shift (g : j.obj R ⟶ j.obj I) : factors e P :=
  DiscFrames.transport (e.functor.obj ((F R).functor.obj ((glue e P).obj M)))
    (frameEquiv e O R M g)

/-- Forgetting the transported frame recovers the translate. -/
def shiftIso (g : j.obj R ⟶ j.obj I) :
    (glue e P).obj (shift e O R M g) ≅ (F R).functor.obj ((glue e P).obj M) :=
  DiscFrames.recover e _ (frameEquiv e O R M g)

/-- Arrows from a translate split into a choice of open trivialization and
an arrow between the corresponding tuples of local modifications. -/
def arrowEquiv : ((F R).functor.obj ((glue e P).obj M) ⟶ (glue e P).obj N) ≃
    Σ g : j.obj R ⟶ j.obj I, shift e O R M g ⟶ N :=
  DiscFrames.intoGlueEquiv e _ N (frameEquiv e O R M)

include O in
/-- The orbit test for membership in the essential image. -/
theorem inImage_iff (Q : T) :
    (∃ M : factors e P, Nonempty ((F R).functor.obj ((glue e P).obj M) ≅ Q)) ↔
    Nonempty ((onOpen e).obj Q ≅ O.orbit.obj (j.obj R)) := by
  constructor
  · rintro ⟨M, ⟨i⟩⟩
    exact ⟨(onOpen e).mapIso i.symm ≪≫ imageIso e O R M⟩
  · rintro ⟨i⟩
    exact DiscFrames.exists_translate e Q (F R) (O.translate R) (O.restrictIso R)
      (i ≪≫ (O.orbitIso R).symm)

end OpenOrbit
end

open FamilyDisc

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test R)) {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left]
  (P : HiggsFiber X a χ h) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)

local notation "e₀" => higgsDiscGluing X R s δ hs a χ h
local notation "r₀" => restrictPair X R s δ hs a χ h
local notation "j₀" => restrictTorsor X R s δ hs a J
local notation "p₀" => productMap X R s δ hs a χ h P E

local instance : IsGroupoid ((QuotientObject.pseudofunctor (familyGroup X G (test R))
    (HiggsFiber.fieldSpace a χ h)).obj (.mk (Opposite.op (away X R s hs)))) :=
  inferInstanceAs (IsGroupoid (QuotientObject.Fiber (familyGroup X G (test R))
    (HiggsFiber.fieldSpace a χ h) (away X R s hs)))

/-- Open orbit data for the specified parameter and reference pair. -/
abbrev PairOrbit := OpenOrbit r₀ P j₀ (unit X R a J) (fun B => HiggsFiber.twistEquivalence E h B)

variable (O : PairOrbit X R s δ hs a χ h P E)
  (M N : PairFactors X R s δ hs a χ h P) (B B' : Picard X J a)

private def differenceHom (D : ContractedProduct B'.inverse B) (Y Z : HiggsFiber X a χ h) :
    (Y.twist E B ⟶ Z.twist E B') ≃ ((HiggsFiber.twistEquivalence E h D.Q).functor.obj Y ⟶ Z) :=
  HiggsFiber.twistHomEquiv E D Y Z

set_option maxHeartbeats 2200000 in
/-- Compute the arrows from a single twist of the glued pair. -/
def shiftedHomEquiv (T : Picard X J a) :=
  OpenOrbit.arrowEquiv e₀ O T M N

set_option maxHeartbeats 2200000 in
/-- The arrow formula for gluing and twisting, with the difference torsor
trivialized over the complement. -/
def productHomEquiv (D : ContractedProduct B'.inverse B) :
    ((p₀).obj (M, B) ⟶ (p₀).obj (N, B')) ≃
    Σ g : (j₀).obj D.Q ⟶ (j₀).obj (unit X R a J), OpenOrbit.shift e₀ O D.Q M g ⟶ N := by
  have f := differenceHom X R a χ h E B B' D ((glue e₀ P).obj M) ((glue e₀ P).obj N)
  have g := shiftedHomEquiv X R s δ hs a χ h P E O M N D.Q
  exact f.trans g

/-- Essential surjectivity follows if open torsors extend and the open orbit
covers all pairs on the complement. -/
theorem productMap_essSurj [(j₀).EssSurj] [O.orbit.EssSurj] : (p₀).EssSurj where
  mem_essImage Q := by
    let Z := O.orbit.objPreimage ((r₀).obj Q)
    let B := (j₀).objPreimage Z
    have k : Nonempty ((r₀).obj Q ≅ O.orbit.obj ((j₀).obj B)) :=
      ⟨(O.orbit.objObjPreimageIso _).symm ≪≫ O.orbit.mapIso ((j₀).objObjPreimageIso Z).symm⟩
    obtain ⟨M, i⟩ := (OpenOrbit.inImage_iff e₀ O B Q).mpr k
    exact ⟨(M, B), i⟩

end Langlands.Ngo.Hitchin.DiscProduct
