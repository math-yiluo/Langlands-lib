import Langlands.Ngo.Hitchin.DiscTwistPoint

/-! # Comparison of three modifications with a twist over one disc -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor TwistBaseChange
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.HiggsFiber
open DiscFrames DiscProduct
open scoped HiggsPair
attribute [local instance] TwistBaseChange.action

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (E : StabilizerEvaluation (G := G) b χ J.toGrp) (P : HiggsFiber X a χ h)
  (I : Picard X J a) {U D K : Over (family X S).left} (i : K ⟶ U) (j : K ⟶ D)
  [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]

local notation "r₀" => restrictFixed U.hom a h
local notation "G₀" => familyGroup X G S
local notation "Z₀" => fieldSpace a χ h
local notation "H₀" => CommGroupScheme.toGrp (centralizer X J a)

/-- A modification of a centralizer torsor relative to the open restriction of `I`. -/
abbrev DiscTorsor := StructuredArrow ((reindex H₀ i).obj (I.pullback U.hom)) (reindex H₀ j)

/-- A modification with fixed field relative to the open restriction of `P`. -/
abbrev DiscModification := StructuredArrow ((QuotientObject.reindex G₀ Z₀ i).obj ((r₀).obj P))
  (QuotientObject.reindex G₀ Z₀ j)

/-- Frame actions written in terms of direct restriction to the open. -/
abbrev OpenFrames (U : Over (family X S).left) :=
  FramedAction (FppfTorsor.pullbackFunctor H₀ U.hom) (restrictFixed U.hom a h)
    (I.pullback U.hom) ((restrictFixed U.hom a h).obj P) (picardAction E a h)

variable (F : P.OpenFrames E I U) (L : DiscTorsor I i j) (M N : P.DiscModification i j)

/-- A centralizer modification, a pair modification and a third modification
identified with the framed translate by means of direct pullbacks. -/
structure FramedDisc where
  R : Picard X J a
  Q : HiggsFiber X a χ h
  g : I.pullback U.hom ⟶ R.pullback U.hom
  f : (r₀).obj P ⟶ (r₀).obj Q
  left : L ≅ directTorsor i j R g
  right : M ≅ directPair i j Q.fixedField f
  result : N ≅ directPair i j (Q.twist E R).fixedField (F.identify R Q f g)

namespace FramedDisc
variable {E P I i j F L M N}

/-- Compare the translated modification with a chosen quotient of the two
restricted torsors. This morphism preserves the field. -/
def compare (c : P.FramedDisc E I i j F L M N) (W : c.Q.DiscTwist E c.R D) :
    N.right ⟶ c.Q.discPair E c.R W :=
  c.result.hom.right ≫ c.Q.discComparison E c.R W

variable (reg : P.RegularOver E U.hom)
  [IsAffineHom ((baseChange U.hom).obj (centralizer X J a).toGrp).X.hom]
  [Flat ((baseChange U.hom).obj (centralizer X J a).toGrp).X.hom]
  [LocallyOfFinitePresentation ((baseChange U.hom).obj (centralizer X J a).toGrp).X.hom]
  (rel : ∀ A, LocallyRelated ((restrictFixed U.hom a h).obj P) A)
  (s : 𝟙_ (Over U.left) ⟶ (I.pullback U.hom).X)

local notation "F₀" => restrictedFrames E P U.hom reg rel (I := I) s

/-- At the puncture the translated point is the class of the two input
points, transported to the restrictions by the comparison maps. -/
lemma compare_apply (c : P.FramedDisc E I i j F₀ L M N)
    (p : Over.mk i.left ⟶ ((r₀).obj P).P.X) (W : c.Q.DiscTwist E c.R D) :
    pairPoint i j N p ≫ (c.compare W).e.iso.hom =
      lift (torsorPoint i j L (toUnit _ ≫ s) ≫ c.left.hom.right.iso.hom)
        (pairPoint i j M p ≫ c.right.hom.right.e.iso.hom) ≫ c.Q.discQuotient E c.R W := by
  have hn := pairPoint_map i j c.result.hom p
  have hl := torsorPoint_map i j c.left.hom (toUnit _ ≫ s)
  have hm := pairPoint_map i j c.right.hom p
  change pairPoint i j N p ≫ c.result.hom.right.e.iso.hom ≫
    (c.Q.discComparison E c.R W).e.iso.hom = _
  rw [← Category.assoc, hn, hl, hm]
  exact P.disc_frame_apply E c.Q c.R i j reg rel s c.f c.g p W

end FramedDisc
end Langlands.Ngo.Hitchin.HiggsFiber
