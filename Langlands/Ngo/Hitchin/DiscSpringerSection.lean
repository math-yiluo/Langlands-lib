import Langlands.Ngo.Hitchin.DiscLoopAction
import Langlands.GroupScheme.Loop.SpringerCriterionProof

/-! # Springer sections from the fields of disc modifications -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscLoop
open DiscFrames TwistBaseChange
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

attribute [local instance] TwistBaseChange.action

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {J' G' : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (E : StabilizerEvaluation (G := G) b χ J.toGrp) (P : HiggsFiber X a χ h)
  {u : (discSpec A).left ⟶ (family X S).left} {U : Over (family X S).left}
  (i : Over.mk ((puncture A).left ≫ u) ⟶ U) (θ : J' ⟶ G')

local notation "r₀" => HiggsFiber.restrictFixed U.hom a h
local notation "j₀" => inclusion A u
local notation "Z₀" => HiggsFiber.fieldSpace a χ h

namespace Coordinates
variable {E P i θ} (c : Coordinates E P i θ) (D : SpringerDatum G')

/-- An equivariant comparison of field spaces carrying the open reference
field at the puncture to the Springer reference section. -/
structure Fields where
  map : (Over.pullback u).obj Z₀ ⟶ (Over.pullback (discSpec A).hom).obj D.V
  equivariant : ∀ {T : Over (discSpec A).left} (g : T ⟶ (discGroup G' A).X)
    (y : T ⟶ (Over.pullback u).obj Z₀),
    ((g ≫ c.d.inv.hom.hom) • y) ≫ map = g • (y ≫ map)
  reference : point (discSpec A).hom D.V (Over.mk (puncture A).left)
    ((point u Z₀ _).symm (changeLeg i j₀ ≫
      point U.hom Z₀ _ (c.p ≫ ((r₀).obj P).a.hom)) ≫ map) = toUnit _ ≫ D.gamma

namespace Fields
variable {c D} (Y : c.Fields D) (M : P.DiscModification i (inclusion A u))

/-- Read the modification's actual field on the torsor in loop coordinates. -/
def sectionMap : (c.pair M).P.SectionMap D.V := by
  refine ⟨M.right.a.hom ≫ Y.map, ?_⟩
  intro T g x
  refine (congrArg (fun z : T ⟶ M.right.P.X => z ≫ M.right.a.hom ≫ Y.map)
    (M.right.P.changeGroup_smul c.d g x)).trans ?_
  rw [← Category.assoc, M.right.a.equivariant, Y.equivariant, Category.assoc]

/-- The direct comparison supplies the prescribed value at the frame. -/
def sections (Q : HiggsFiber X a χ h) (f : (r₀).obj P ⟶ (r₀).obj Q)
    (v : M ⟶ directPair i j₀ Q.fixedField f) : D.Sections (c.pair M) := by
  refine ⟨Y.sectionMap M, ?_⟩
  change point (discSpec A).hom D.V _ (pairPoint i j₀ M c.p ≫ M.right.a.hom ≫ Y.map) = _
  have hp := pairPoint_field i j₀ Q.fixedField f v c.p
  rw [← Category.assoc, (point u Z₀ _).eq_symm_apply.mpr hp]
  exact Y.reference

/-- The Grassmannian class lies in the Springer fibre. -/
def springerPoint (Q : HiggsFiber X a χ h) (f : (r₀).obj P ⟶ (r₀).obj Q)
    (v : M ⟶ directPair i j₀ Q.fixedField f) : D.fibre.toFunctor.obj A :=
  ⟨Quotient.mk _ (c.pair M), (D.mem_fibre_iff _).mpr ⟨Y.sections M Q f v⟩⟩

variable [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]
  {I : Picard X J a} {F : P.OpenFrames E I U}
  {L : HiggsFiber.DiscTorsor I i (inclusion A u)}
  {M N : P.DiscModification i (inclusion A u)}
  (w : P.FramedDisc E I i (inclusion A u) F L M N)
  (v : 𝟙_ (Over U.left) ⟶ (I.pullback U.hom).X) (hw : DiscProduct.PunctureFormula w v)
  [Flat J'.X.hom] [IsSeparated D.V.hom] (hf : D.Fixes θ)

/-- The actual output field in loop coordinates is the descended Springer section. -/
theorem twistSection_eq :
    c.twistSection w v hw hf (Y.sections M w.Q w.f w.right.hom) =
      Y.sections N (w.Q.twist E w.R) (F.identify w.R w.Q w.f w.g) w.result.hom :=
  (SpringerDatum.sectionUniqueness D (c.pair N)).elim _ _

include hw in
/-- The Picard action takes the Springer point of the input to the
Springer point of the translated modification. -/
theorem springer_smul [IsAffineHom J'.X.hom] [IsAffineHom G'.X.hom]
    [IsCommMonObj J'.X] [LocallyOfFinitePresentation J'.X.hom]
    (ht : TwistedTorsorStatement.{u}) (he : D.Extends θ) :
    (D.picardAction ht hf he A).smul (Quotient.mk _ (c.picard v L))
      (Y.springerPoint M w.Q w.f w.right.hom) =
    Y.springerPoint N (w.Q.twist E w.R) (F.identify w.R w.Q w.f w.g) w.result.hom :=
  Subtype.ext (c.springer_val w v hw hf ht he _ rfl)

end Fields
end Coordinates
end Langlands.Ngo.Hitchin.DiscLoop
