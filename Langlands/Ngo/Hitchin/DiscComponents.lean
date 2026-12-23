import Langlands.Ngo.Hitchin.DiscActionComparison

/-! # Component comparisons for the two input tuples and their translate -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000

open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

open FamilyDisc

namespace FramedAction
open DiscFrames

variable {ι₁ : Type u} {Y Z T U : Type (u+1)} [Category.{u} Y] [Category.{u} Z]
  [Category.{u} T] [Category.{u} U] [gU : IsGroupoid U]
  {V W : ι₁ → Type (u+1)} [∀ i, Category.{u} (V i)] [∀ i, Category.{u} (W i)]
  {V' W' : ι₁ → Type (u+1)} [∀ i, Category.{u} (V' i)] [∀ i, Category.{u} (W' i)]
  {L : ∀ i, Z ⥤ W i} {D : ∀ i, V i ⥤ W i}
  {L' : ∀ i, U ⥤ W' i} {D' : ∀ i, V' i ⥤ W' i}
  {A : Z} {P : U} {t : Y × T ⥤ T}
  (e : Y ≌ Patches L D) (p : T ≌ Patches L' D')
  (B : FramedAction (onOpen e) (onOpen p) A P t)
  (X : Modifications L D A) (M N : Modifications L' D' P)

/-- A simultaneous realization of three tuples by framed global objects
in which the third object is the translate of the second by the first. -/
structure Components where
  R : Y
  Q : T
  g : A ⟶ (onOpen e).obj R
  f : P ⟶ (onOpen p).obj Q
  left (i : ι₁) : X i ≅ onDisc e R g i
  right (i : ι₁) : M i ≅ onDisc p Q f i
  result (i : ι₁) : N i ≅ onDisc p (t.obj (R, Q)) (B.identify R Q f g) i

local notation "d" => Functor.asEquivalence (framedGlue p P)

def components : Components e p B X M ((act e d B).obj (X, M)) where
  R := (DiscFrames.glue e A).obj X
  Q := (DiscFrames.glue p P).obj M
  g := (glueFrame e X).inv
  f := (glueFrame p M).inv
  left := glueDisc e X
  right := glueDisc p M
  result := actDisc e p B X M

omit gU in
def componentsFor (I : Y) (Q : T) (t : Y × T ⥤ T)
    (F : FramedAction (onOpen e) (onOpen p) ((onOpen e).obj I) ((onOpen p).obj Q) t)
    (L₀ : factors e I) (M₀ : factors p Q) (c : IsGroupoid U) :=
  letI := c
  components e p F L₀ M₀

end FramedAction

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

variable (F : PairFrames X R s δ hs a χ h P E) (L : PicardFactors X R s δ hs a J)
  (M : PairFactors X R s δ hs a χ h P)

local notation "I₀" => unit X R a J
local notation "N₀" => Functor.obj (localAction X R s δ hs a χ h P E F) (L, M)

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

private def actionComponentsAux := FramedAction.componentsFor e₁ e₀ I₀ P t₀ F L M

/-- Gluing realizes the two inputs and their local translate simultaneously. -/
def actionComponents : FramedAction.Components e₁ e₀ F L M N₀ :=
  actionComponentsAux X R s δ hs a χ h P E F L M (by
    dsimp +instances only [QuotientObject.pseudofunctor, LocallyDiscrete.mkPseudofunctor,
      pseudofunctorOfIsLocallyDiscrete, Cat.str, Cat.of, Bundled.of, Opposite.unop_op]
    infer_instance)

end Langlands.Ngo.Hitchin.DiscProduct
