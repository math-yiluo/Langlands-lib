import Langlands.Ngo.Hitchin.DiscLoopTwist
import Langlands.Ngo.Hitchin.DiscReferencePoint
import Langlands.Ngo.Hitchin.GerbeDiscPoint

/-! # The action on framed modifications in loop coordinates -/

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

/-- Puncture inclusion over a specified base. -/
abbrev inclusion {Y : Scheme.{u}} (A : CommAlgCat.{u} k) (u : (discSpec A).left ⟶ Y) :
    Over.mk ((puncture A).left ≫ u) ⟶ Over.mk u :=
  Over.homMk (puncture A).left rfl

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (E : StabilizerEvaluation (G := G) b χ J.toGrp) (P : HiggsFiber X a χ h)
  {u : (discSpec A).left ⟶ (family X S).left} {U : Over (family X S).left}
  (i : Over.mk ((puncture A).left ≫ u) ⟶ U) (θ : J' ⟶ G')

local notation "G₀" => familyGroup X G S
local notation "J₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "r₀" => HiggsFiber.restrictFixed U.hom a h
local notation "r₁" => HiggsFiber.restrictFixed u a h
local notation "j₀" => inclusion A u

/-- Group coordinates and a point of the reference torsor at which
stabilizer evaluation agrees with the specified loop homomorphism. -/
structure Coordinates where
  e : (baseChange u).obj J₀ ≅ discGroup J' A
  d : (baseChange u).obj G₀ ≅ discGroup G' A
  p : Over.mk i.left ⟶ ((r₀).obj P).P.X
  evaluation : ∀ {T : Over (discSpec A).left} (z : T ⟶ (discGroup J' A).X)
    (t : T ⟶ Over.mk (puncture A).left),
    point u (G₀).X T ((z ≫ ((baseChange (discSpec A).hom).map θ).hom.hom)⁻¹ ≫ d.inv.hom.hom) =
      P.evaluate E ((Over.map u).map t ≫ P.referencePoint i j₀ p)
        (point u (J₀).X T (z ≫ e.inv.hom.hom))⁻¹

namespace Coordinates
variable {E P i θ} (c : Coordinates E P i θ)

/-- Read the centralizer modification in the chosen coordinates. -/
def picard {I : Picard X J a} (v : 𝟙_ (Over U.left) ⟶ (I.pullback U.hom).X)
    (L : HiggsFiber.DiscTorsor I i j₀) : Framed J' A :=
  framed c.e L.right (torsorPoint i j₀ L (toUnit _ ≫ v))

/-- Read the underlying framed torsor of a pair modification. -/
def pair (M : P.DiscModification i j₀) : Framed G' A :=
  framed c.d M.right.P (pairPoint i j₀ M c.p)

/-- The evaluation condition on the reference point gives the integral
frame law at the puncture point of any direct realization. -/
theorem frameLaw (Q : HiggsFiber X a χ h) {M : P.DiscModification i j₀}
    (f : (r₀).obj P ⟶ (r₀).obj Q) (m : M ⟶ directPair i j₀ Q.fixedField f) :
    FrameLaw c.e c.d θ (P := ((r₁).obj Q).P) (a := Q.restrictedAction E u)
      (pairPoint i j₀ M c.p ≫ m.right.e.iso.hom) := by
  let _ := Q.action E
  refine FrameLaw.mk (a := Q.restrictedAction E u) ?_ ?_
  · intro T y g x
    exact TwistedTorsor.pullback_commute (H := J₀) (R := Q.pair.bundle)
      (Q.action_commute E) u y g x
  · intro T z t
    exact P.realized_action E Q i j₀ f m c.p t _ _ (c.evaluation z t)

variable [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]
  {I : Picard X J a} {F : P.OpenFrames E I U}
  {L : HiggsFiber.DiscTorsor I i (inclusion A u)}
  {M N : P.DiscModification i (inclusion A u)}
  (w : P.FramedDisc E I i (inclusion A u) F L M N)
  (v : 𝟙_ (Over U.left) ⟶ (I.pullback U.hom).X) (hw : DiscProduct.PunctureFormula w v)

include hw in
/-- Equality with the loop Picard action for every stable locus containing
the class of the input pair. -/
theorem act_val [IsAffineHom J'.X.hom] [IsAffineHom G'.X.hom] [Flat J'.X.hom]
    (ht : TwistedTorsorStatement.{u}) {Z : Set (Grassmannian G' A)} (hs : Loop.Picard.Stable θ Z)
    (z : Z) (hz : z.val = Quotient.mk _ (c.pair M)) :
    (Loop.Picard.act ht hs (Quotient.mk _ (c.picard v L)) z).val = Quotient.mk _ (c.pair N) := by
  let W := w.Q.pullbackTwist E w.R (Over.mk u)
  exact FrameLaw.act_val_of_maps (a := w.Q.restrictedAction E u) W ht hs
    (torsorPoint i j₀ L (toUnit _ ≫ v))
    (pairPoint i j₀ M c.p) (pairPoint i j₀ N c.p) w.left.hom.right w.right.hom.right.e
    (w.compare W).e (c.frameLaw w.Q w.f w.right.hom) (hw c.p W) z hz

variable {D : SpringerDatum G'} [Flat J'.X.hom] [IsSeparated D.V.hom] (hf : D.Fixes θ)

/-- Twisting the input section and transporting it to the output representative. -/
def twistSection (s : D.Sections (c.pair M)) : D.Sections (c.pair N) := by
  let W := w.Q.pullbackTwist E w.R (Over.mk u)
  let m := w.right.inv.right.e
  let y := pairPoint i j₀ M c.p ≫ w.right.hom.right.e.iso.hom
  have hy : y ≫ m.iso.hom = pairPoint i j₀ M c.p := by
    unfold y m
    rw [pairPoint_map i j₀ w.right.hom c.p, pairPoint_map i j₀ w.right.inv c.p]
  let s' := s.transport (y := framed c.d ((r₁).obj w.Q).P y) (m.changeGroup c.d) hy
  exact FrameLaw.twistSection (a := w.Q.restrictedAction E u) (c.frameLaw w.Q w.f w.right.hom)
    (torsorPoint i j₀ L (toUnit _ ≫ v) ≫ w.left.hom.right.iso.hom) W hf s'
    (pairPoint i j₀ N c.p) (w.compare W).e (hw c.p W)

include hw in
/-- On the Springer fibre this gives the usual Picard action. -/
theorem springer_val [IsAffineHom J'.X.hom] [IsAffineHom G'.X.hom]
    [IsCommMonObj J'.X] [LocallyOfFinitePresentation J'.X.hom]
    (ht : TwistedTorsorStatement.{u}) (he : D.Extends θ)
    (z : D.fibre.toFunctor.obj A) (hz : z.val = Quotient.mk _ (c.pair M)) :
    ((D.picardAction ht hf he A).smul (Quotient.mk _ (c.picard v L)) z).val =
      Quotient.mk _ (c.pair N) :=
  c.act_val w v hw ht (SpringerDatum.stable hf he Set.univ A) z hz

end Coordinates
end Langlands.Ngo.Hitchin.DiscLoop
