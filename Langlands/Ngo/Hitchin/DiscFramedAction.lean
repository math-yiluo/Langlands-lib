import Langlands.Ngo.Hitchin.DiscAtMark
import Langlands.Ngo.Hitchin.FramedDisc

/-! # Direct local model of the Picard action on indexed modifications -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000

attribute [local instance] TwistBaseChange.action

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
local notation "e₁" => torsors X R s δ hs a J
local notation "t₀" => picardAction E a h

local notation "G₀" => familyGroup X G (test R)
local notation "H₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "u₀" => away X R s hs
local notation "I₀" => unit X R a J
local notation "i₁" => punctureOpen X R s δ hs
local notation "j₂" => punctureIn X R s δ
local notation "r₀" => HiggsFiber.restrictFixed (Over.hom u₀) a h

variable (F : PairFrames X R s δ hs a χ h P E) (L : PicardFactors X R s δ hs a J)
  (M : PairFactors X R s δ hs a χ h P) (x : s)

local notation "v₀" => HiggsFiber.fixedFieldEquivalence a χ h
local notation "N₀" => Functor.obj (localAction X R s δ hs a χ h P E F) (L, M)

local instance : IsAffineHom (H₀).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
local instance : Flat (H₀).X.hom := inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
local instance : LocallyOfFinitePresentation (H₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))
local instance : IsAffineHom (G₀).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (family X (test R)).hom inferInstance
local instance : Flat (G₀).X.hom :=
  inferInstanceAs (Flat (pullback.snd G.X.hom (family X (test R)).hom))
local instance : LocallyOfFinitePresentation (G₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom (family X (test R)).hom))

/-- Express a transported frame action with direct restriction functors. -/
def openFrames : P.OpenFrames E I₀ u₀ := by
  unfold PairFrames at F
  dsimp +instances only [QuotientObject.pseudofunctor, FppfTorsor.pseudofunctor,
    LocallyDiscrete.mkPseudofunctor, pseudofunctorOfIsLocallyDiscrete, Cat.str, Cat.of,
    Bundled.of, Opposite.unop_op] at F
  rw [restrictPair_eq X R s δ hs a χ h, restrictTorsor_eq (J := J) X R s δ hs a] at F
  exact F

/-- The individual Picard modification relative to the directly restricted unit. -/
def torsorAt : HiggsFiber.DiscTorsor I₀ (i₁ x) (j₂ x) := L x

/-- The individual Higgs modification relative to the directly restricted pair. -/
def pairAt : P.DiscModification (i₁ x) (j₂ x) := by
  unfold PairFactors factors at M
  dsimp +instances only [QuotientObject.pseudofunctor, LocallyDiscrete.mkPseudofunctor,
    pseudofunctorOfIsLocallyDiscrete, Quiver.Hom.toLoc, Functor.toCatHom,
    Cat.str, Cat.of, Bundled.of, Opposite.unop_op, Quiver.Hom.unop_op] at M
  exact M x

local notation "j₀" => restrictTorsor X R s δ hs a J
local notation "r₁" => restrictPair X R s δ hs a χ h

local notation "j₁" => FppfTorsor.pullbackFunctor H₀ (Over.hom u₀)

private def openTorsorMap (B : Picard X J a) (g : (j₀).obj I₀ ⟶ (j₀).obj B) :
    (j₁).obj I₀ ⟶ (j₁).obj B := by
  rw [restrictTorsor_eq (J := J) X R s δ hs a] at g
  exact g

private def openPairMap (Q : HiggsFiber X a χ h) (f : (r₁).obj P ⟶ (r₁).obj Q) :
    (r₀).obj P ⟶ (r₀).obj Q := by
  dsimp +instances only [QuotientObject.pseudofunctor, LocallyDiscrete.mkPseudofunctor,
    pseudofunctorOfIsLocallyDiscrete, Cat.str, Cat.of, Bundled.of, Opposite.unop_op] at f
  rw [restrictPair_eq X R s δ hs a χ h] at f
  exact f

local notation "g₁" => openTorsorMap (J := J) X R s δ hs a
local notation "f₁" => openPairMap X R s δ hs a χ h P

set_option maxHeartbeats 1800000

private def torsorAtIso (B : Picard X J a) (g : (j₀).obj I₀ ⟶ (j₀).obj B)
    (l : L x ≅ DiscFrames.onDisc (P := (j₀).obj I₀) e₁ B g x) :
    torsorAt X R s δ hs a L x ≅
      DiscFrames.directTorsor (I := (j₁).obj I₀) (i₁ x) (j₂ x) B (g₁ B g) := by
  let z := torsorDisc (I := (j₁).obj I₀) X R s δ hs B (g₁ B g) x
  dsimp +instances only [FppfTorsor.pseudofunctor, LocallyDiscrete.mkPseudofunctor,
    pseudofunctorOfIsLocallyDiscrete, Quiver.Hom.toLoc, Functor.toCatHom,
    Cat.str, Cat.of, Bundled.of, Opposite.unop_op, Quiver.Hom.unop_op] at l z
  exact l ≪≫ z

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 3000000

private def pairAtIso (Q : HiggsFiber X a χ h) (f : (r₁).obj P ⟶ (r₁).obj Q)
    (m : M x ≅ DiscFrames.onDisc (P := (r₁).obj P) e₀ Q f x) :
    pairAt X R s δ hs a χ h P M x ≅
      DiscFrames.directPair (A := (r₀).obj P) (i₁ x) (j₂ x) Q.fixedField f := by
  have z := markPairIso X R s δ hs v₀ P M Q f x m
  dsimp +instances only [markPair, pairAt, curve, HiggsFiber.restrictFixed,
    HiggsFiber.fixedFieldEquivalence, CategoryTheory.Equivalence.mk, HiggsFiber.toFixedField] at z ⊢
  exact z

local notation "F₀" => openFrames X R s δ hs a χ h P E F

private theorem openIdentify (B : Picard X J a) (Q : HiggsFiber X a χ h)
    (g : (j₀).obj I₀ ⟶ (j₀).obj B) (f : (r₁).obj P ⟶ (r₁).obj Q) :
    f₁ ((t₀).obj (B, Q)) (F.identify B Q f g) = (F₀).identify B Q (f₁ Q f) (g₁ B g) := by
  rfl

/-- The two modifications and their translate admit simultaneous direct
models on each disc, with the action on open frames prescribed by `F`. -/
def framedActionAt : P.FramedDisc E I₀ (i₁ x) (j₂ x) F₀
    (torsorAt X R s δ hs a L x) (pairAt X R s δ hs a χ h P M x)
    (pairAt X R s δ hs a χ h P N₀ x) := by
  let c := actionComponents X R s δ hs a χ h P E F L M
  refine ⟨c.R, c.Q, g₁ c.R c.g, f₁ c.Q c.f, ?_, ?_, ?_⟩
  · exact torsorAtIso X R s δ hs a L x c.R c.g (c.left x)
  · exact pairAtIso X R s δ hs a χ h P M x c.Q c.f (c.right x)
  · rw [← openIdentify X R s δ hs a χ h P E F c.R c.Q c.g c.f]
    exact pairAtIso X R s δ hs a χ h P N₀ x ((t₀).obj (c.R, c.Q))
      (F.identify c.R c.Q c.f c.g) (c.result x)

end Langlands.Ngo.Hitchin.DiscProduct
