import Langlands.Ngo.Hitchin.PicardFrameComponent
import Langlands.GroupScheme.TorsorExcisionFull

/-! # Transport of open frames under global comparisons -/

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

variable {ι₀ : Type u} {U : Type w} [Category.{v} U] [IsGroupoid U]
  {V W : ι₀ → Type w} [∀ i, Category.{v} (V i)] [∀ i, Category.{v} (W i)]
  {L : ∀ i, U ⥤ W i} {D : ∀ i, V i ⥤ W i} {A : U}
  {T : Type w} [Groupoid.{v} T] (e : T ≌ Patches L D)
  {I : Type z} (m : Modifications L D A ≌ Discrete I)

/-- Record the discrete local classes of a global object with an open frame. -/
def frameClassifier : StructuredArrow A (e.functor ⋙ away L D) ⥤ Discrete I :=
  StructuredArrow.pre A e.functor (away L D) ⋙ separateFunctor L D A ⋙ m.functor

instance : (frameClassifier e m).IsEquivalence := by
  let := Functor.isEquivalence_of_iso (assembleSeparate L D A).symm
  let := Functor.isEquivalence_of_comp_left (assemble L D A) (separateFunctor L D A)
  unfold frameClassifier
  infer_instance

theorem frameLabel_eq_iff {B F : T} {S S' : Type*}
    (c : S ≃ (A ⟶ (e.functor.obj B).left)) (d : S' ≃ (A ⟶ (e.functor.obj F).left))
    (w : S) (v : S') : frameLabel e m B c w = frameLabel e m F d v ↔
      ∃ f : B ⟶ F, c w ≫ (e.functor ⋙ away L D).map f = d v := by
  let Y := StructuredArrow.mk (T := e.functor ⋙ away L D) (Y := B) (c w)
  let Z := StructuredArrow.mk (T := e.functor ⋙ away L D) (Y := F) (d v)
  let H := frameClassifier e m
  change (H.obj Y).as = (H.obj Z).as ↔ _
  constructor
  · intro h
    let g : Y ⟶ Z := H.preimage (eqToHom (Discrete.ext h))
    exact ⟨g.right, StructuredArrow.w g⟩
  · rintro ⟨f, hf⟩
    exact Discrete.eq_of_hom (H.map (show Y ⟶ Z from StructuredArrow.homMk f hf))

end DiscFrames

namespace DiscProduct
open FamilyDisc

section
variable {Y : Scheme.{u}} {K : GroupScheme Y} {I : FppfTorsor K}
  (U : Over Y) [Flat ((baseChange U.hom).obj K).X.hom]
  [LocallyOfFinitePresentation ((baseChange U.hom).obj K).X.hom]
  (v : Over.mk (𝟙 U.left) ⟶ (I.pullback U.hom).X)
  (B F : FppfTorsor K) (w : U ⟶ B.X) (f : B ⟶ F)

theorem openFrameEquiv_map :
    openFrameEquiv (I := I) U v B w ≫ (pullbackFunctor K U.hom).map f =
      openFrameEquiv (I := I) U v F (w ≫ f.iso.hom) := by
  let c := openFrameEquiv (I := I) U v F
  let g := openFrameEquiv (I := I) U v B w
  let y := c.symm (g ≫ (pullbackFunctor K U.hom).map f)
  have hy : c y = g ≫ (pullbackFunctor K U.hom).map f := c.apply_symm_apply _
  have he : y = w ≫ f.iso.hom := by
    apply Over.OverMorphism.ext
    have ht := openFrameEquiv_eval (I := I) U v F y
    change (v ≫ (c y).iso.hom).left ≫ pullback.fst F.X.hom U.hom = y.left at ht
    rw [hy] at ht
    change (v ≫ g.iso.hom ≫ ((pullbackFunctor K U.hom).map f).iso.hom).left ≫ _ = _ at ht
    rw [← Category.assoc, Over.comp_left, Category.assoc, Excision.pullbackFunctor_map_fst,
      ← Category.assoc, show (v ≫ g.iso.hom).left ≫ pullback.fst B.X.hom U.hom = w.left from
        openFrameEquiv_eval (I := I) U v B w] at ht
    exact ht.symm
  exact hy.symm.trans (congrArg c he)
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

variable (B F : Picard X J a) (w : away X R s hs ⟶ B.X) (v : away X R s hs ⟶ F.X)

theorem picardOpenFrame_map (f : B ⟶ F) :
    picardOpenFrame X R s δ hs a B w ≫ (j₀).map f =
      picardOpenFrame X R s δ hs a F (w ≫ f.iso.hom) := by
  have : Flat ((baseChange (U₀).hom).obj K₀).X.hom :=
    inferInstanceAs (Flat (pullback.snd (pullback.snd J.X.hom a.left) (U₀).hom))
  have : LocallyOfFinitePresentation ((baseChange (U₀).hom).obj K₀).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation
      (pullback.snd (pullback.snd J.X.hom a.left) (U₀).hom))
  exact openFrameEquiv_map (I := I₀) U₀ (unitSection (J := J) X R s hs a) B F w f

theorem frameLoops_eq_iff :
    frameLoops X R s δ hs a χ h P E q O B w = frameLoops X R s δ hs a χ h P E q O F v ↔
      ∃ f : B ⟶ F, w ≫ f.iso.hom = v := by
  unfold frameLoops
  rw [DiscFrames.frameLabel_eq_iff]
  apply exists_congr
  intro f
  change picardOpenFrame X R s δ hs a B w ≫ (j₀).map f = picardOpenFrame X R s δ hs a F v ↔ _
  rw [picardOpenFrame_map, Equiv.apply_eq_iff_eq]
end
end DiscProduct
end Langlands.Ngo.Hitchin
