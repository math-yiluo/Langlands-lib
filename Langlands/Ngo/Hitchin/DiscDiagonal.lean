import Langlands.Ngo.Hitchin.DiscOrbit

/-! # Local presentations of a global difference torsor -/

noncomputable section
universe u v w z
open CategoryTheory

namespace Langlands.Ngo.Hitchin.DiscFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type u} {U : Type w} [Category.{v} U]
  {V W : ι → Type w} [∀ i, Category.{v} (V i)] [∀ i, Category.{v} (W i)]
  {L : ∀ i, U ⥤ W i} {D : ∀ i, V i ⥤ W i}
  {T : Type z} [Category.{v} T] (e : T ≌ Patches L D) {A : U}

local notation "j" => e.functor ⋙ away L D

theorem glueFrame_natural {M N : Modifications L D A} (f : M ⟶ N) :
    (glueFrame e M).inv ≫ (j).map ((glue e A).map f) = (glueFrame e N).inv := by
  have h := congrArg (away L D).map
    (e.counitIso.inv.naturality ((assemble L D A).map f).right)
  rw [Functor.map_comp, Functor.map_comp] at h
  change 𝟙 A ≫ (glueFrame e N).inv = _ at h
  exact h.symm.trans (Category.id_comp _)

/-- The framed functor with underlying functor exactly `glue`. -/
def framedGlue (A : U) : Modifications L D A ⥤ StructuredArrow A (j) where
  obj M := StructuredArrow.mk (Y := (glue e A).obj M) (glueFrame e M).inv
  map f := StructuredArrow.homMk ((glue e A).map f) (glueFrame_natural e f)
  map_id M := StructuredArrow.hom_ext _ _ ((glue e A).map_id M)
  map_comp f g := StructuredArrow.hom_ext _ _ ((glue e A).map_comp f g)

/-- Returning to patches after framed gluing recovers assembly. -/
def framedGlueIso (A : U) :
    framedGlue e A ⋙ StructuredArrow.pre A e.functor (away L D) ≅ assemble L D A := by
  refine NatIso.ofComponents (fun M => StructuredArrow.isoMk (e.counitIso.app (patch M))
    ((glueFrame e M).inv_hom_id)) ?_
  intro M N f
  apply StructuredArrow.hom_ext
  exact e.counitIso.hom.naturality ((assemble L D A).map f).right

variable [IsGroupoid U]

instance (A : U) : (framedGlue e A).IsEquivalence := by
  let := Functor.isEquivalence_of_iso (framedGlueIso e A).symm
  exact Functor.isEquivalence_of_comp_right _ (StructuredArrow.pre A e.functor (away L D))

/-- A tuple of modifications and an identification of its gluing with the
specified global object. -/
structure Presentation (A : U) (Y : T) where
  mods : Modifications L D A
  compare : (glue e A).obj mods ≅ Y

namespace Presentation

variable {e} {Y : T} (p q : Presentation e A Y)

/-- The reference trivialization transported along the comparison. -/
def frame : A ⟶ (j).obj Y :=
  (glueFrame e p.mods).inv ≫ (j).map p.compare.hom

/-- Change of the local modifications compatible with the global comparison. -/
def Related : Prop :=
  ∃ f : p.mods ⟶ q.mods, (glue e A).map f ≫ q.compare.hom = p.compare.hom

theorem related_iff : p.Related q ↔ p.frame = q.frame := by
  constructor
  · rintro ⟨f, h⟩
    unfold frame
    rw [← h, Functor.map_comp, ← Category.assoc, glueFrame_natural]
  · intro h
    have w : (glueFrame e p.mods).inv ≫ (j).map (p.compare.hom ≫ q.compare.inv) =
        (glueFrame e q.mods).inv := by
      unfold frame at h
      rw [Functor.map_comp, ← Category.assoc, h, Category.assoc, ← Functor.map_comp,
        q.compare.hom_inv_id, (j).map_id, Category.comp_id]
    let g : (framedGlue e A).obj p.mods ⟶ (framedGlue e A).obj q.mods :=
      StructuredArrow.homMk _ w
    obtain ⟨f, hf⟩ := (framedGlue e A).map_surjective g
    have he : (glue e A).map f = p.compare.hom ≫ q.compare.inv :=
      congrArg (fun k => k.right) hf
    exact ⟨f, by rw [he, Category.assoc, q.compare.inv_hom_id, Category.comp_id]⟩

variable (e A Y)

theorem frame_surjective : Function.Surjective (frame (e := e) (A := A) (Y := Y)) := by
  intro g
  let X := StructuredArrow.mk (T := j) (Y := Y) g
  let M := (framedGlue e A).objPreimage X
  let i : (framedGlue e A).obj M ≅ X := (framedGlue e A).objObjPreimageIso X
  exact ⟨⟨M, (StructuredArrow.proj A (j)).mapIso i⟩, StructuredArrow.w i.hom⟩

/-- Changes of local representative with the comparison retained. -/
def changes : Setoid (Presentation e A Y) where
  r p q := p.Related q
  iseqv := by
    constructor <;> intros <;> simp only [related_iff] at * <;> grind

/-- Local representatives up to change of tuple classify open identifications
of the global object with the reference. -/
def frameEquiv : Quotient (changes e A Y) ≃ ((j).obj Y ⟶ A) :=
  (Equiv.ofBijective (Quotient.lift (s := changes e A Y) frame
    (fun p q h => (related_iff p q).mp h)) (by
      constructor
      · intro x y
        induction x using Quotient.inductionOn with | _ p =>
        induction y using Quotient.inductionOn with | _ q =>
        exact fun h => Quotient.sound ((related_iff p q).mpr h)
      · intro g
        obtain ⟨p, hp⟩ := frame_surjective e A Y g
        exact ⟨Quotient.mk _ p, hp⟩)).trans
    { toFun := fun f => inv f
      invFun := fun f => inv f
      left_inv := fun _ => IsIso.inv_inv
      right_inv := fun _ => IsIso.inv_inv }

end Presentation
end Langlands.Ngo.Hitchin.DiscFrames

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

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
local notation "j₀" => restrictTorsor X R s δ hs a J
local notation "p₀" => productMap X R s δ hs a χ h P E

local instance : IsGroupoid ((QuotientObject.pseudofunctor (familyGroup X G (test R))
    (HiggsFiber.fieldSpace a χ h)).obj (.mk (Opposite.op (away X R s hs)))) :=
  inferInstanceAs (IsGroupoid (QuotientObject.Fiber (familyGroup X G (test R))
    (HiggsFiber.fieldSpace a χ h) (away X R s hs)))

variable (O : PairOrbit X R s δ hs a χ h P E)
  (M N : PairFactors X R s δ hs a χ h P) (B B' : Picard X J a)

local notation "e₁" => torsors X R s δ hs a J
local notation "A₁" => CategoryTheory.Functor.obj j₀ (unit X R a J)

/-- Local Picard tuples glued to the given torsor, up to isomorphisms
commuting with their global comparison. -/
abbrev LocalClasses (T : Picard X J a) :=
  Quotient (DiscFrames.Presentation.changes e₁ A₁ T)

/-- Trivialization of the global torsor determined by a local presentation. -/
def localFrame (T : Picard X J a) : LocalClasses X R s δ hs a T ≃ ((j₀).obj T ⟶ A₁) :=
  DiscFrames.Presentation.frameEquiv e₁ A₁ T

/-- Diagonal arrow data with the translating tuple normalized to the
specified global difference torsor. -/
def DiagonalHom (D : ContractedProduct B'.inverse B) :=
  Σ c : LocalClasses X R s δ hs a D.Q,
    OpenOrbit.shift e₀ O D.Q M (localFrame X R s δ hs a D.Q c) ⟶ N

set_option maxHeartbeats 2500000 in
/-- All arrows of the gluing and twisting construction, expressed in local
data with the comparison to the global difference retained. -/
def diagonalHomEquiv (D : ContractedProduct B'.inverse B) :
    DiagonalHom X R s δ hs a χ h P E O M N B B' D ≃ ((p₀).obj (M, B) ⟶ (p₀).obj (N, B')) :=
  (Equiv.sigmaCongrLeft (β := fun g => OpenOrbit.shift e₀ O D.Q M g ⟶ N)
    (localFrame X R s δ hs a D.Q)).trans
      (productHomEquiv X R s δ hs a χ h P E O M N B B' D).symm

end Langlands.Ngo.Hitchin.DiscProduct
