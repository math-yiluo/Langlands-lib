import Langlands.Endoscopy.Weighted.OpenFrameEquivalence
import Langlands.Endoscopy.Weighted.FramedTestTransport
import Langlands.Endoscopy.Weighted.GeometricPicardPoints
import Langlands.Ngo.FamilyDiscChange

/-! # Coefficient automorphisms and Frobenius on marked Picard modifications -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc FramedTorsor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 10000
attribute [local instance] TwistBaseChange.action

section
variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  {R : CommAlgCat.{u} k} (s : Finset X.left) (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
  (e : R ≅ R)
local notation "U₀" => away X R s hs
local instance : Mono (U₀).hom := by unfold away; dsimp; infer_instance

/-- The test automorphism induced by changing coefficients. -/
abbrev coefficientShift : test R ≅ test R := (algSpec (.of k)).mapIso e.op

private theorem awayMap_inverse :
    (awayMap X e.hom s hs).left ≫ (awayMap X e.inv s hs).left = 𝟙 (U₀).left := by
  let b := (Over.pullback X.hom).mapIso (coefficientShift e)
  have w : (awayMap X e.hom s hs).left ≫ (U₀).hom = (U₀).hom ≫ b.hom.left :=
    Over.w (awayMap X e.hom s hs)
  have v : (awayMap X e.inv s hs).left ≫ (U₀).hom = (U₀).hom ≫ b.inv.left :=
    Over.w (awayMap X e.inv s hs)
  rw [← cancel_mono (U₀).hom, Category.assoc, v, ← Category.assoc, w,
    Category.assoc, Over.hom_left_inv_left, Category.comp_id]
  exact (Category.id_comp (U₀).hom).symm

/-- Coefficient change preserves the complement of the closed fibres. -/
def awayShift : (U₀).left ≅ (U₀).left where
  hom := (awayMap X e.hom s hs).left
  inv := (awayMap X e.inv s hs).left
  hom_inv_id := awayMap_inverse X s hs e
  inv_hom_id := awayMap_inverse X s hs e.symm

variable {A : Over (Spec (CommRingCat.of k))} {C : Over X.left}
  (f : test R ⟶ A) (hf : (coefficientShift e).hom ≫ f = f) (a : Parameter X C A)

theorem awayShift_square (hf : (coefficientShift e).hom ≫ f = f) :
    (awayShift X s hs e).hom ≫ (U₀).hom =
      (U₀).hom ≫ (testCurveShift f (coefficientShift e) hf a).hom.left :=
  Over.w (awayMap X e.hom s hs)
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
local notation "U₀" => away X R s hs
local notation "b₀" => openFrameEquivalence X R s δ hs c₀ χ h P E q O
local instance : Mono (U₀).hom := by unfold away; dsimp; infer_instance
variable (e : R ≅ R) (hf : (coefficientShift e).hom ≫ f = f)
local notation "r₀" => coefficientShift e
local notation "d₀" => awayShift X s hs e
local notation "w₀" => awayShift_square X s hs e f a hf
local notation "V₀" => Over.mk (Over.Hom.left (c₀))
local notation "t₀" => testCurveShift f r₀ hf a
local notation "u₀" => restrictClassesEquiv J.toGrp (V := V₀) (U := U₀) t₀ d₀ w₀

/-- Change coefficients on the local Picard tuples using open frames. -/
def loopShift : MulAut L₀ := (b₀).symm.trans ((u₀).trans b₀)

local notation "σ₀" => loopShift X R s δ hs f χ h P E q O e hf

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left] in
theorem loopShift_apply (B : FramedTorsor H₀ U₀) :
    (σ₀) ((b₀) B.cls) = (b₀) (@restrictObj _ J.toGrp V₀ V₀ U₀ U₀
      (t₀).hom (d₀).hom w₀ B).cls := by
  change (b₀) ((u₀) ((b₀).symm ((b₀) B.cls))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem markedLoopHom_shift (z : L₀) :
    (g₀) ((σ₀) z) = (testShift f r₀ hf).hom ≫ (g₀) z := by
  obtain ⟨v,rfl⟩ := (b₀).surjective z
  obtain ⟨B,rfl⟩ := cls_surjective v
  rw [loopShift_apply, openFrameEquivalence_apply, openFrameEquivalence_apply,
    markedLoopHom_frameLoops, markedLoopHom_frameLoops]
  exact framedPoint_shift_open Y f r₀ hf d₀ w₀ j B

end

section
open Langlands.GroupScheme.GaloisPoint

variable (k : Type u) [Field k] [Finite k]
local notation "R₁" => CommAlgCat.of k (AlgebraicClosure k)
local notation "A₁" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- Change coefficients by geometric Frobenius. -/
abbrev frobeniusChange : R₁ ≅ R₁ :=
  CommAlgCat.isoMk (FiniteField.geometricFrobenius k (AlgebraicClosure k))

/-- The canonical geometric test of the ground field. -/
abbrev geometricProjection : test R₁ ⟶ A₁ := Over.homMk (test R₁).hom (Category.comp_id _)

theorem geometricProjection_fixed :
    (coefficientShift (frobeniusChange k)).hom ≫ geometricProjection k = geometricProjection k := by
  apply Over.OverMorphism.ext
  exact Over.w (coefficientShift (frobeniusChange k)).hom

end

section
open Langlands.GroupScheme.GaloisPoint
variable {k : Type u} [Field k] [Finite k] [PerfectField k]
local notation "R₁" => CommAlgCat.of k (AlgebraicClosure k)
variable (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  {a : Parameter X C (Over.mk (𝟙 (Spec (CommRingCat.of k))))}
  {x : (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ⟶ X}
  {J : CommGroupScheme C.left} [IsAffineHom J.X.hom] [Smooth J.X.hom]
  (Y : RigidifiedRepresentation X J a x)
local notation "f₁" => geometricProjection k
local notation "c₁" => CategoryTheory.Functor.map (Over.pullback X.hom) f₁ ≫ a
variable {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left]
  (P : HiggsFiber X ((Over.pullback X.hom).map (geometricProjection k) ≫ a) χ h)
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  (q : ReferenceSections X (CommAlgCat.of k (AlgebraicClosure k)) s δ
    ((Over.pullback X.hom).map (geometricProjection k) ≫ a) χ h P)
  (O : V.left.Opens)
  {rs : C.left.Opens} (he : E.IsGerbePresentation O) (hu : χ.left ⁻¹ᵁ rs ≤ O)
  (hi : Set.range ((away X (CommAlgCat.of k (AlgebraicClosure k)) s hs).hom ≫
    ((Over.pullback X.hom).map (geometricProjection k) ≫ a).left) ⊆ rs)
  (ht : PunctureSections X (CommAlgCat.of k (AlgebraicClosure k)) s δ
    ((Over.pullback X.hom).map (geometricProjection k) ≫ a) J)
  (j : markedTest X ((geometricProjection k) ≫ x) ⟶ away X (CommAlgCat.of k (AlgebraicClosure k)) s hs)
  (p : Over.mk j.left ⟶ ((HiggsFiber.restrictFixed (away X (CommAlgCat.of k (AlgebraicClosure k)) s hs).hom
    ((Over.pullback X.hom).map (geometricProjection k) ≫ a) h).obj P).P.X)
  (hr : DiscReferencesRegular X (CommAlgCat.of k (AlgebraicClosure k)) s δ
    ((Over.pullback X.hom).map (geometricProjection k) ≫ a) χ h P q O)

local notation "H₁" => CommGroupScheme.toGrp (centralizer X J c₁)
local notation "L₁" => LoopPicard X R₁ s δ c₁ J
local instance : IsAffineHom (H₁).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom (c₁).left inferInstance
local instance : Flat (H₁).X.hom :=
  inferInstanceAs (Flat (pullback.snd J.X.hom (c₁).left))
local instance : LocallyOfFinitePresentation (H₁).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom (c₁).left))
local instance : CommGroup L₁ := loopGroup (J := J) X R₁ s δ c₁
local notation "g₁" => markedLoopHom X R₁ s δ hs Y f₁ χ h P E q O he hu hi ht j p hr

/-- Frobenius on local Picard modifications of a rational parameter. -/
abbrev loopFrobenius : MulAut L₁ :=
  loopShift X R₁ s δ hs f₁ χ h P E q O (frobeniusChange k) (geometricProjection_fixed k)

theorem markedLoopHom_frobenius (z : L₁) :
    (g₁) (loopFrobenius X s δ hs χ h P E q O z) =
      geometricFrobeniusOnPoints k Y.group.toGrp ((g₁) z) :=
  markedLoopHom_shift X R₁ s δ hs Y f₁ χ h P E q O he hu hi ht j p hr
    (frobeniusChange k) (geometricProjection_fixed k) z
end
end Langlands.Ngo.Hitchin.DiscProduct
