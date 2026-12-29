import Langlands.Ngo.Hitchin.DiscLoopProduct
import Langlands.Ngo.Hitchin.PicardFrameMarks

/-! # Picard gluing with a prescribed tuple of loop classes -/

noncomputable section
universe u v w z
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

namespace DiscFrames

private def labelHom {C : Type*} [Category* C] {I : Type*}
    (m : C ≌ Discrete I) (c : C) (i : I) :
    (c ⟶ m.inverse.obj ⟨i⟩) ≃ PLift ((m.functor.obj c).as = i) where
  toFun f := ⟨Discrete.eq_of_hom (m.functor.map f ≫ (m.counitIso.app ⟨i⟩).hom)⟩
  invFun h := m.functor.preimage
    (eqToHom (Discrete.ext h.down) ≫ (m.counitIso.app ⟨i⟩).inv)
  left_inv _ := m.functor.map_injective (Subsingleton.elim _ _)
  right_inv _ := Subsingleton.elim _ _

variable {ι₀ : Type u} {U : Type w} [Category.{v} U] [IsGroupoid U]
  {V W : ι₀ → Type w} [∀ i, Category.{v} (V i)] [∀ i, Category.{v} (W i)]
  {L : ∀ i, U ⥤ W i} {D : ∀ i, V i ⥤ W i} {A : U}
  {T : Type w} [Groupoid.{v} T] (e : T ≌ Patches L D)
  {I : Type z} (m : Modifications L D A ≌ Discrete I)
  (Y : T) {S : Type*} (c : S ≃ (A ⟶ (e.functor.obj Y).left))

/-- The tuple obtained by transferring a frame to every puncture. -/
def frameLabel (s : S) : I := (m.functor.obj (onDisc e Y (c s))).as

/-- A frame with given label is precisely a comparison to the corresponding
glued object. -/
def frameLabelEquiv (i : I) :
    ((glue e A).obj (m.inverse.obj ⟨i⟩) ≅ Y) ≃ {s // frameLabel e m Y c s = i} := by
  let d : S ≃ ((e.functor.obj Y).left ⟶ A) := c.trans
    { toFun := fun f => inv f
      invFun := fun f => inv f
      left_inv := fun _ => IsIso.inv_inv
      right_inv := fun _ => IsIso.inv_inv }
  let r : ((glue e A).obj (m.inverse.obj ⟨i⟩) ≅ Y) ≃
      (Y ≅ (glue e A).obj (m.inverse.obj ⟨i⟩)) :=
    ⟨Iso.symm, Iso.symm, fun _ => rfl, fun _ => rfl⟩
  refine r.trans <| (Groupoid.isoEquivHom _ _).trans <|
    (intoGlueEquiv e Y (m.inverse.obj ⟨i⟩) d).trans <|
    (Equiv.sigmaCongrRight ?_).trans (Equiv.sigmaPLiftEquivSubtype _)
  intro s
  have h : transport (e.functor.obj Y) (d s) = onDisc e Y (c s) := by
    change transport (e.functor.obj Y) (inv (c s)) = _
    unfold transport
    rw [IsIso.inv_inv]
    rfl
  exact (eqToIso h).homFromEquiv.trans (labelHom m _ i)
end DiscFrames

namespace DiscProduct
open FamilyDisc

section
variable {Y : Scheme.{u}} {K : GroupScheme Y} {B I : FppfTorsor K}
  (U : Over Y) [Flat ((baseChange U.hom).obj K).X.hom]
  [LocallyOfFinitePresentation ((baseChange U.hom).obj K).X.hom]
  (v : Over.mk (𝟙 U.left) ⟶ (I.pullback U.hom).X)

/-- A section over a test is a map from a torsor with a specified frame. -/
def openFrameEquiv (B : FppfTorsor K) :
    (U ⟶ B.X) ≃ (I.pullback U.hom ⟶ B.pullback U.hom) :=
  let e : U ≅ (Over.map U.hom).obj (Over.mk (𝟙 U.left)) :=
    Over.isoMk (Iso.refl _) (by simp)
  let g : FppfTorsor.trivial ((baseChange U.hom).obj K) ⟶ I.pullback U.hom :=
    (I.pullback U.hom).ofSection v
  e.homFromEquiv.trans <| ((Over.mapPullbackAdj U.hom).homEquiv _ B.X).trans <|
    (B.pullback U.hom).trivializationEquiv.symm.trans <|
      (asIso g).homFromEquiv (Z := B.pullback U.hom)
end

section
variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test R)) {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ)
  (P : HiggsFiber X a χ h) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  (q : ReferenceSections X R s δ a χ h P) (O : V.left.Opens)

local notation "U₀" => away X R s hs
local notation "K₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "I₀" => unit X R a J
local notation "j₀" => restrictTorsor X R s δ hs a J
local notation "e₀" => torsors X R s δ hs a J
local notation "m₀" => loopPicardEquivalence X R s δ hs a χ h P E q O
local notation "g₀" => loopGlue X R s δ hs a χ h P E q O

variable (B : Picard X J a)

/-- Read a section of the torsor away from the marks as an open frame. -/
def picardOpenFrame : (U₀ ⟶ B.X) ≃ ((j₀).obj I₀ ⟶ (j₀).obj B) := by
  have : Flat ((baseChange (U₀).hom).obj K₀).X.hom :=
    inferInstanceAs (Flat (pullback.snd (pullback.snd J.X.hom a.left) (U₀).hom))
  have : LocallyOfFinitePresentation ((baseChange (U₀).hom).obj K₀).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation
      (pullback.snd (pullback.snd J.X.hom a.left) (U₀).hom))
  exact openFrameEquiv (I := I₀) U₀ (unitSection (J := J) X R s hs a) B

/-- Local Picard classes of a global torsor equipped with a frame on the open. -/
def frameLoops (v : U₀ ⟶ B.X) : LoopPicard X R s δ a J :=
  DiscFrames.frameLabel e₀ m₀ B (picardOpenFrame X R s δ hs a B) v

/-- Classify the comparisons with a fixed tuple of loops by their open sections. -/
def frameLoopsEquiv (z : LoopPicard X R s δ a J) :
    (g₀ z ≅ B) ≃ {v // frameLoops X R s δ hs a χ h P E q O B v = z} :=
  DiscFrames.frameLabelEquiv e₀ m₀ B (picardOpenFrame X R s δ hs a B) z

theorem exists_loopGlue_iff :
    (∃ z, Nonempty (g₀ z ≅ B)) ↔ Nonempty (U₀ ⟶ B.X) := by
  constructor
  · rintro ⟨z, ⟨i⟩⟩
    exact ⟨(frameLoopsEquiv X R s δ hs a χ h P E q O B z i).val⟩
  · rintro ⟨v⟩
    exact ⟨_, ⟨(frameLoopsEquiv X R s δ hs a χ h P E q O B _).symm ⟨v, rfl⟩⟩⟩
end

open TopologicalSpace
local notation "R₀" k => CommAlgCat.of k k

/-- Finitely many geometric Picard objects can be obtained by gluing at
common marks, for all choices of the disc coordinates and reference frames. -/
theorem exists_loop_marks {k : Type u} [Field k] [IsAlgClosed k]
    (X : Over (Spec (CommRingCat.of k))) [IsIntegral X.left] [NoetherianSpace X.left]
    [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
    {C T : Over X.left} (a : Parameter X C (test (R₀ k))) {J : CommGroupScheme C.left}
    [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
    {rs : C.left.Opens} {π : T ⟶ C} {W : Over X.left}
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    [Surjective (π.left ∣_ rs)] [Surjective W.hom] (H : RegularTorusChart rs π W J M)
    (ha : (a.left ⁻¹' (rs : Set C.left)).Nonempty)
    {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
    (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) (P : HiggsFiber X a χ h)
    (E : StabilizerEvaluation (G := G) b χ J.toGrp) (O : V.left.Opens)
    {I : Type v} [Finite I] (B : I → Picard X J a)
    (s : Finset X.left) (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) :
    ∃ t : Finset X.left, s ⊆ t ∧ (∀ x : t, IsClosed ({x.val} : Set X.left)) ∧
      ∀ (r : Finset X.left) (hr : ∀ x : r, IsClosed ({x.val} : Set X.left)), t ⊆ r →
        Set.range ((away X (R₀ k) r hr).hom ≫ a.left) ⊆ rs ∧
        ∀ (δ : ∀ x : r, Coordinate X x) (q : ReferenceSections X (R₀ k) r δ a χ h P)
          (i : I), ∃ z, Nonempty (loopGlue X (R₀ k) r δ hr a χ h P E q O z ≅ B i) := by
  obtain ⟨t, hst, ht, he⟩ := exists_picard_marks X a H ha B s hs
  exact ⟨t, hst, ht, fun r hr htr => ⟨(he r hr htr).1, fun δ q i =>
    (exists_loopGlue_iff X (R₀ k) r δ hr a χ h P E q O (B i)).mpr ((he r hr htr).2 i)⟩⟩

end DiscProduct
end Langlands.Ngo.Hitchin
