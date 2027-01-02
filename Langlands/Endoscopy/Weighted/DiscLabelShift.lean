import Langlands.Endoscopy.Weighted.FramedDiscRestriction
import Langlands.Endoscopy.Weighted.MarkedLoopFrobenius

/-! # Coefficient automorphisms on individual Picard factors -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open DiscLoop FamilyDisc FramedTorsor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 10000

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  {R : CommAlgCat.{u} k} (e : R ≅ R)

/-- Tensor the automorphism with the identity of the residue field. -/
def atPointShift (x : X.left) : atPoint X x R ≅ atPoint X x R := by
  letI := scalars X x
  exact CommAlgCat.isoMk (Algebra.TensorProduct.congr
    (AlgEquiv.refl (R := X.left.residueField x) (A₁ := X.left.residueField x)) (CommAlgCat.algEquivOfIso e))

theorem atPointShift_hom (x : X.left) :
    (atPointShift X e x).hom = atPointMap X e.hom x := rfl

section
variable {K : CommRingCat.{u}} {A : CommAlgCat.{u} K} (v : A ≅ A)

/-- The automorphism of the whole disc induced on power series. -/
def wholeShift : (discSpec A).left ≅ (discSpec A).left :=
  (Over.forget _).mapIso ((algSpec (.of (PowerSeries K))).mapIso ((disc K).mapIso v).op)

/-- The corresponding automorphism on the puncture. -/
def puncturedShift : (puncturedSpec A).left ≅ (puncturedSpec A).left :=
  (Over.forget _).mapIso ((algSpec (.of (PowerSeries K))).mapIso ((Langlands.GroupScheme.Loop.punctured K).mapIso v).op)

theorem puncturedShift_square :
    (puncturedShift v).hom ≫ (puncture A).left = (puncture A).left ≫ (wholeShift v).hom :=
  (puncture_naturality v.hom).symm
end

variable (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  {C : Over X.left} {A : Over (Spec (CommRingCat.of k))} (a : Parameter X C A)
  (f : test R ⟶ A) (hf : (coefficientShift e).hom ≫ f = f) (x : s)
local notation "c₀" => CategoryTheory.Functor.map (Over.pullback X.hom) f ≫ a
local notation "V₀" => Over.mk (Over.Hom.left (c₀))
local notation "d₀" => FamilyDisc.discMap X x R (δ x)
local notation "D₀" => discOverParameter X R s δ c₀ x
local notation "j₀" => discToParameterCurve X R s δ c₀ x
local notation "W₀" => discPuncture X R s δ c₀ x
local notation "v₀" => atPointShift X e x
local notation "l₀" => puncturedShift v₀
local notation "t₀" => testCurveShift f (coefficientShift e) hf a

/-- The automorphism of the disc viewed over the parameter values. -/
def discTestShift : D₀ ≅ D₀ :=
  Over.isoMk (wholeShift v₀) (by
    change (wholeShift v₀).hom ≫ d₀ ≫ (c₀).left = d₀ ≫ (c₀).left
    have h : (wholeShift v₀).hom ≫ d₀ = d₀ ≫ (t₀).hom.left :=
      discMap_naturality X e.hom x (δ x)
    rw [← Category.assoc, h, Category.assoc]
    exact congrArg (d₀ ≫ ·) (Over.w (t₀).hom))

local notation "b₀" => discTestShift X e s δ a f hf x

theorem discTestShift_square : (j₀) ≫ (t₀).hom = (b₀).hom ≫ (j₀) :=
  Over.OverMorphism.ext (discMap_naturality X e.hom x (δ x)).symm

theorem discPuncture_square : (l₀).hom ≫ (W₀).hom = (W₀).hom ≫ (b₀).hom.left :=
  puncturedShift_square v₀

variable (J : CommGroupScheme C.left) [IsAffineHom J.X.hom]
local notation "H₀" => CommGroupScheme.toGrp (centralizer X J c₀)
local notation "K₀" => Functor.obj (baseChange (d₀ ≫ Over.Hom.left (c₀))) J.toGrp
local notation "m₀" => discPuncture_square X e s δ a f hf x
local notation "u₀" => discLabelEquiv X R s δ c₀ J x
local notation "B₀" => CommRingCat.of (atPoint X x R)
local notation "G₀" => Functor.obj (baseChange d₀) H₀
local notation "L₀" => Grassmannian (k := B₀) G₀ (selfTest B₀)
private local instance : IsAffineHom (K₀).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom _ inferInstance
private local instance : IsCommMonObj (K₀).X :=
  inferInstanceAs (IsCommMonObj ((CommGroupScheme.baseChange (D₀).hom).obj J).X)
local notation "α₀" => restrictClassesEquiv J.toGrp (V := D₀) (U := W₀) b₀ l₀ m₀

/-- Pullback on one Picard factor, in Grassmannian coordinates. -/
def discLabelShift : L₀ ≃ L₀ := (u₀).symm.trans ((α₀).toEquiv.trans u₀)

local notation "σ₀" => discLabelShift X e s δ a f hf x J

theorem discLabelShift_apply (z : Classes K₀ W₀) :
    (σ₀) ((u₀) z) = (u₀) ((α₀) z) := by
  change (u₀) ((α₀) ((u₀).symm ((u₀) z))) = _
  rw [Equiv.symm_apply_apply]

section
private theorem labelShiftAffine : IsAffineHom (G₀).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ (d₀)
    (MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom (c₀).left inferInstance)
omit [IsAffineHom J.X.hom] in
private theorem labelShiftComm : IsCommMonObj (G₀).X :=
  inferInstanceAs (IsCommMonObj
    ((CommGroupScheme.baseChange d₀).obj (centralizer X J c₀)).X)

local notation "mul₀" => @Langlands.GroupScheme.Loop.Picard.mul B₀ (selfTest B₀) G₀
  (labelShiftComm X s δ a f x J) twistedTorsorStatement (labelShiftAffine X s δ a f x J)

theorem discLabelEquiv_mul (p q : Classes K₀ W₀) : (u₀) (p * q) = mul₀ ((u₀) p) ((u₀) q) := by
  unfold discLabelEquiv
  exact @discEquiv_mul B₀ (selfTest B₀) G₀ K₀ _ inferInstance inferInstance
    (labelShiftComm X s δ a f x J) (labelShiftAffine X s δ a f x J) p q

theorem discLabelShift_mul (y z : L₀) : (σ₀) (mul₀ y z) = mul₀ ((σ₀) y) ((σ₀) z) := by
  obtain ⟨p,rfl⟩ := (u₀).surjective y
  obtain ⟨q,rfl⟩ := (u₀).surjective z
  rw [← discLabelEquiv_mul, discLabelShift_apply, map_mul, discLabelEquiv_mul,
    discLabelShift_apply, discLabelShift_apply]
end

variable [PerfectField k] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
local notation "U₀" => away X R s hs
local notation "i₀" => punctureOpen X R s δ hs x
local notation "r₀" => awayShift X s hs e
local notation "w₀" => awayShift_square X s hs e f a hf
local notation "v₁" => punctureOpen_square X R s δ c₀ x hs
local notation "R₀" => discRestriction X R s δ c₀ J x hs
private local instance : Mono (U₀).hom := by unfold away; dsimp; infer_instance
private local instance : IsAffineHom (H₀).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom (c₀).left inferInstance

include a hf in
theorem punctureOpen_shift :
    (i₀).left ≫ (r₀).hom = (l₀).hom ≫ (i₀).left := by
  have h : (j₀).left ≫ (t₀).hom.left = (b₀).hom.left ≫ (j₀).left :=
    congrArg Over.Hom.left (discTestShift_square X e s δ a f hf x)
  rw [← cancel_mono (U₀).hom, Category.assoc, w₀, ← Category.assoc, v₁,
    Category.assoc, h, Category.assoc, v₁, ← Category.assoc (l₀).hom,
    discPuncture_square, Category.assoc]

local notation "β₀" => restrictClassesEquiv J.toGrp (V := V₀) (U := U₀) t₀ r₀ w₀

theorem discRestriction_shift (t : Classes H₀ U₀) :
    (R₀) ((β₀) t) = (α₀) ((R₀) t) :=
  @restrictClasses_square _ J.toGrp V₀ D₀ U₀ W₀ j₀ (i₀).left v₁ (t₀).hom (r₀).hom w₀
    (b₀).hom (l₀).hom m₀ (discTestShift_square X e s δ a f hf x)
    (punctureOpen_shift X e s δ a f hf x hs) t

variable {J} [Smooth J.X.hom] {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ)
  (P : HiggsFiber X ((Over.pullback X.hom).map f ≫ a) χ h)
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  (q : ReferenceSections X R s δ ((Over.pullback X.hom).map f ≫ a) χ h P) (O : V.left.Opens)
private local instance : Flat (H₀).X.hom :=
  inferInstanceAs (Flat (pullback.snd J.X.hom (c₀).left))
private local instance : LocallyOfFinitePresentation (H₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom (c₀).left))
private local instance : CommGroup (LoopPicard X R s δ c₀ J) := loopGroup (J := J) X R s δ c₀
local notation "g₀" => openFrameEquivalence X R s δ hs c₀ χ h P E q O
local notation "Σ₀" => loopShift X R s δ hs f χ h P E q O e hf

theorem loopShift_at (z : LoopPicard X R s δ c₀ J) : (Σ₀) z x = (σ₀) (z x) := by
  obtain ⟨t,rfl⟩ := (g₀).surjective z
  have h : (Σ₀) ((g₀) t) = (g₀) ((β₀) t) := by
    change (g₀) ((β₀) ((g₀).symm ((g₀) t))) = _
    rw [MulEquiv.symm_apply_apply]
  rw [h, openFrameEquivalence_disc, openFrameEquivalence_disc, discLabelShift_apply,
    discRestriction_shift]
end Langlands.Ngo.Hitchin.DiscProduct
