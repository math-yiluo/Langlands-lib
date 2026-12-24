import Langlands.Ngo.Hitchin.DiscFramedAction

/-! # Puncture formula for the action obtained from a regular gerbe -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc DiscFrames

set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Formula

open scoped HiggsPair

/-- The point formula at a puncture relative to a specified section of the
open Picard torsor, simultaneously for all quotient presentations on the disc. -/
abbrev PunctureFormula {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
    {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
    {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
    {E : StabilizerEvaluation (G := G) b χ J.toGrp} {P : HiggsFiber X a χ h}
    {I : Picard X J a} {U D K : Over (family X S).left} {i : K ⟶ U} {j : K ⟶ D}
    [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]
    {F : P.OpenFrames E I U} {L : HiggsFiber.DiscTorsor I i j}
    {M N : P.DiscModification i j} (c : P.FramedDisc E I i j F L M N)
    (v : 𝟙_ (Over U.left) ⟶ (I.pullback U.hom).X) : Prop :=
  ∀ (p : Over.mk i.left ⟶ ((HiggsFiber.restrictFixed U.hom a h).obj P).P.X)
    (W : c.Q.DiscTwist E c.R D),
    pairPoint i j N p ≫ (c.compare W).e.iso.hom =
      lift (torsorPoint i j L (toUnit _ ≫ v) ≫ c.left.hom.right.iso.hom)
        (pairPoint i j M p ≫ c.right.hom.right.e.iso.hom) ≫ c.Q.discQuotient E c.R W

end Formula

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

attribute [local instance] TwistBaseChange.action

local notation "i₀" => Over.hom (FamilyDisc.away X R s hs)
local notation "J₁" => Functor.obj (baseChange i₀) (CommGroupScheme.toGrp (centralizer X J a))

local instance : IsAffineHom (J₁).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ i₀
    (MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance)
local instance : Flat (J₁).X.hom :=
  inferInstanceAs (Flat (pullback.snd (pullback.snd J.X.hom a.left) i₀))
local instance : LocallyOfFinitePresentation (J₁).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd (pullback.snd J.X.hom a.left) i₀))

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {U : V.left.Opens} {rs : C.left.Opens} (he : E.IsGerbePresentation U)
  (hu : χ.left ⁻¹ᵁ rs ≤ U) (hi : Set.range ((FamilyDisc.away X R s hs).hom ≫ a.left) ⊆ rs)

local notation "I₀" => unit X R a J
local notation "u₀" => FamilyDisc.away X R s hs
local notation "i₁" => punctureOpen X R s δ hs
local notation "j₂" => punctureIn X R s δ

/-- The distinguished frame of the Picard unit on the complement of the marks. -/
def unitSection : 𝟙_ (Over (u₀).left) ⟶ (FppfTorsor.pullback I₀ i₀).X :=
  (1 : 𝟙_ (Over (u₀).left) ⟶ (J₁).X)

local notation "v₀" => unitSection (J := J) X R s hs a
local notation "F₀" => gerbeFrames X R s δ hs a χ h P E he hu hi
local notation "F₁" => HiggsFiber.restrictedFrames E P i₀
  (HiggsFiber.regularOver_of_band P he.band hu hi)
  (FieldConjugacy.locallyRelated (HiggsFiber.fieldConjugacy_of_gerbe h he hu hi) _)
  (I := I₀) v₀

variable (L : PicardFactors X R s δ hs a J) (M : PairFactors X R s δ hs a χ h P) (x : s)

local notation "L₀" => torsorAt X R s δ hs a L x
local notation "M₀" => pairAt X R s δ hs a χ h P M x
local notation "N₀" => pairAt X R s δ hs a χ h P
  (Functor.obj (localAction X R s δ hs a χ h P E F₀) (L, M)) x

/-- The direct comparison for the frame action supplied by the gerbe. -/
def gerbeActionAt : P.FramedDisc E I₀ (i₁ x) (j₂ x) F₁ L₀ M₀ N₀ :=
  framedActionAt X R s δ hs a χ h P E F₀ L M x

local notation "c₀" => gerbeActionAt X R s δ hs a χ h P E he hu hi L M x

/-- The local action sends the puncture point to the class of the two
input points in any model of the restricted twist on this disc. -/
theorem gerbeActionAt_apply : PunctureFormula c₀ v₀ :=
  HiggsFiber.FramedDisc.compare_apply (i := i₁ x) (j := j₂ x)
    (P.regularOver_of_band he.band hu hi)
    (FieldConjugacy.locallyRelated (HiggsFiber.fieldConjugacy_of_gerbe h he hu hi) _)
    v₀ c₀

end Langlands.Ngo.Hitchin.DiscProduct
