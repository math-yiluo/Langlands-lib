import Langlands.Endoscopy.Weighted.DiscMarkedProduct
import Langlands.Ngo.Hitchin.PicardFrameTransport

/-! # Evaluating the open Picard frame at a mark -/

noncomputable section
universe u v w z
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 9000

namespace DiscFrames
variable {ι₀ : Type u} {U : Type w} [Category.{v} U]
  {V W : ι₀ → Type w} [∀ i, Category.{v} (V i)] [∀ i, Category.{v} (W i)]
  {L : ∀ i, U ⥤ W i} {D : ∀ i, V i ⥤ W i} {A : U}
  {T : Type w} [Groupoid.{v} T] (e : T ≌ Patches L D)
  {I : Type z} (m : Modifications L D A ≌ Discrete I)

theorem frameLabel_glue (i : I) {S : Type*}
    (c : S ≃ (A ⟶ (e.functor.obj ((glue e A).obj (m.inverse.obj ⟨i⟩))).left)) :
    frameLabel e m _ c (c.symm (glueFrame e (m.inverse.obj ⟨i⟩)).inv) = i := by
  unfold frameLabel
  rw [Equiv.apply_symm_apply]
  let f : onDisc e _ (glueFrame e (m.inverse.obj ⟨i⟩)).inv ⟶ m.inverse.obj ⟨i⟩ :=
    fun j => (glueDisc e _ j).inv
  exact Discrete.eq_of_hom (m.functor.map f ≫ (m.counitIso.app ⟨i⟩).hom)

end DiscFrames

namespace DiscProduct
open FamilyDisc
attribute [local instance] TwistBaseChange.action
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
local notation "H₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "L₀" => LoopPicard X R s δ a J
local notation "g₀" => loopGlue X R s δ hs a χ h P E q O
local notation "e₀" => torsors X R s δ hs a J
local notation "m₀" => loopPicardEquivalence X R s δ hs a χ h P E q O
local notation "l₀" => frameLoops X R s δ hs a χ h P E q O

/-- The section of the glued torsor away from all modifying discs. -/
def loopOpenSection (z : L₀) : U₀ ⟶ (g₀ z).X :=
  (picardOpenFrame X R s δ hs a (g₀ z)).symm
    (DiscFrames.glueFrame e₀ ((m₀).inverse.obj ⟨z⟩)).inv

local notation "u₀" => loopOpenSection X R s δ hs a χ h P E q O

theorem frameLoops_openSection (z : L₀) : l₀ (g₀ z) (u₀ z) = z :=
  DiscFrames.frameLabel_glue e₀ m₀ z (picardOpenFrame X R s δ hs a (g₀ z))

variable (x : test R ⟶ X) (j : markedTest X x ⟶ away X R s hs)

theorem loopSection_eq (z : L₀) :
    loopSection X R s δ hs a χ h P E q O x j z = j ≫ u₀ z := by
  have : Flat ((baseChange (U₀).hom).obj H₀).X.hom :=
    inferInstanceAs (Flat (pullback.snd (pullback.snd J.X.hom a.left) (U₀).hom))
  have : LocallyOfFinitePresentation ((baseChange (U₀).hom).obj H₀).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation
      (pullback.snd (pullback.snd J.X.hom a.left) (U₀).hom))
  have hv := openFrameEquiv_eval (I := unit X R a J) U₀
    (unitSection (J := J) X R s hs a) (g₀ z) (u₀ z)
  change (_ ≫ (picardOpenFrame X R s δ hs a (g₀ z) (u₀ z)).iso.hom).left ≫ _ = _ at hv
  unfold loopOpenSection at hv
  rw [Equiv.apply_symm_apply] at hv
  exact Over.OverMorphism.ext (congrArg (j.left ≫ ·) hv)

theorem markedLoop_frameLoops (B : Picard X J a) (v : U₀ ⟶ B.X) :
    IsIsomorphic (markedLoop X R s δ hs a χ h P E q O x j (l₀ B v))
      (⟨B, j ≫ v⟩ : rigidifiedPicard X J a x) := by
  let z := l₀ B v
  obtain ⟨f,hf⟩ := (frameLoops_eq_iff X R s δ hs a χ h P E q O (g₀ z) B (u₀ z) v).mp
    (frameLoops_openSection X R s δ hs a χ h P E q O z)
  apply Groupoid.isIsomorphic_iff_nonempty_hom.mpr
  refine ⟨⟨f, ?_⟩⟩
  change loopSection X R s δ hs a χ h P E q O x j z ≫ f.iso.hom = j ≫ v
  rw [loopSection_eq, Category.assoc, hf]

end
section
variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  {A : Over (Spec (CommRingCat.of k))} {a : Parameter X C A} {x : A ⟶ X}
  {J : CommGroupScheme C.left} [IsAffineHom J.X.hom] [Smooth J.X.hom]
  (Y : RigidifiedRepresentation X J a x) (f : test R ⟶ A)
  {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left]
  (P : HiggsFiber X ((Over.pullback X.hom).map f ≫ a) χ h)
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  (q : ReferenceSections X R s δ ((Over.pullback X.hom).map f ≫ a) χ h P) (O : V.left.Opens)
  {rs : C.left.Opens} (he : E.IsGerbePresentation O) (hu : χ.left ⁻¹ᵁ rs ≤ O)
  (hi : Set.range ((away X R s hs).hom ≫ ((Over.pullback X.hom).map f ≫ a).left) ⊆ rs)
  (ht : PunctureSections X R s δ ((Over.pullback X.hom).map f ≫ a) J)
  (j : markedTest X (f ≫ x) ⟶ away X R s hs)
  (p : Over.mk j.left ⟶ ((HiggsFiber.restrictFixed (away X R s hs).hom
    ((Over.pullback X.hom).map f ≫ a) h).obj P).P.X)
  (hr : DiscReferencesRegular X R s δ ((Over.pullback X.hom).map f ≫ a) χ h P q O)

local notation "c₀" => CategoryTheory.Functor.map (Over.pullback X.hom) f ≫ a
local notation "H₀" => CommGroupScheme.toGrp (centralizer X J c₀)
local notation "L₀" => LoopPicard X R s δ c₀ J
local instance : IsAffineHom (H₀).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom (c₀).left inferInstance
local instance : Flat (H₀).X.hom :=
  inferInstanceAs (Flat (pullback.snd J.X.hom (c₀).left))
local instance : LocallyOfFinitePresentation (H₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom (c₀).left))
local instance : CommGroup L₀ := loopGroup (J := J) X R s δ c₀
local notation "g₀" => markedLoopHom X R s δ hs Y f χ h P E q O he hu hi ht j p hr
local notation "l₀" => frameLoops X R s δ hs c₀ χ h P E q O

/-- A tuple read off from a framed torsor glues to its point marked by evaluation. -/
theorem markedLoopHom_frameLoops (B : Picard X J c₀) (v : away X R s hs ⟶ B.X) :
    (g₀) (l₀ B v) = framedPoint Y f ⟨B, j ≫ v⟩ := by
  rw [markedLoopHom_apply, framedPoint_eq_iff]
  exact markedLoop_frameLoops X R s δ hs c₀ χ h P E q O (f ≫ x) j B v

end
end DiscProduct
end Langlands.Ngo.Hitchin
