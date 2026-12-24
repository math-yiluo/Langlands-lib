import Langlands.Ngo.Hitchin.FramedDisc

/-! # Fields and stabilizers evaluated at a puncture frame -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor TwistBaseChange
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

attribute [local instance] TwistBaseChange.action

namespace DiscFrames

variable {S : Scheme.{u}} {G : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D)
  {A : QuotientObject.Fiber G Z U}
  {M : StructuredArrow ((QuotientObject.reindex G Z i).obj A) (QuotientObject.reindex G Z j)}
  (Q : QuotientObject G Z) (f : A ⟶ (QuotientObject.pullbackFunctor G Z U.hom).obj Q)
  (v : M ⟶ directPair i j Q f) (p : Over.mk i.left ⟶ A.P.X)

/-- In a direct realization, evaluation at the point on the restricted
torsor recovers the open field viewed from the other leg of the span. -/
lemma realized_field :
    point D.hom Q.P.X _ (pairPoint i j M p ≫ v.right.e.iso.hom) ≫ Q.a.hom =
      changeLeg i j ≫ point U.hom Z _ (p ≫ A.a.hom) := by
  rw [pairPoint_map i j v p, directPair_point i j Q f p, Category.assoc,
    ← point_map, ← f.comm, ← Category.assoc p]
  rfl

include v in
/-- The field of a modification at its puncture point agrees with the
reference field. Only the existence of a direct realization is used. -/
lemma pairPoint_field :
    point D.hom Z _ (pairPoint i j M p ≫ M.right.a.hom) =
      changeLeg i j ≫ point U.hom Z _ (p ≫ A.a.hom) := by
  rw [← v.right.comm, ← Category.assoc]
  exact (point_map D.hom Q.a.hom _).trans (realized_field i j Q f v p)

end DiscFrames

namespace HiggsFiber
open DiscFrames
open scoped HiggsPair

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (E : StabilizerEvaluation (G := G) b χ J.toGrp) (P Q : HiggsFiber X a χ h)
  {U D K : Over (family X S).left} (i : K ⟶ U) (j : K ⟶ D)

local notation "r₀" => restrictFixed U.hom a h
local notation "G₀" => familyGroup X G S
local notation "J₀" => CommGroupScheme.toGrp (centralizer X J a)

/-- The chosen open reference point viewed over the curve from the disc. -/
def referencePoint (p : Over.mk i.left ⟶ ((r₀).obj P).P.X) :
    (Over.map D.hom).obj (Over.mk j.left) ⟶ P.pair.bundle.X :=
  changeLeg i j ≫ point U.hom P.pair.bundle.X _ p

lemma realized_liftField {M : P.DiscModification i j} (f : (r₀).obj P ⟶ (r₀).obj Q)
    (v : M ⟶ directPair i j Q.fixedField f) (p : Over.mk i.left ⟶ ((r₀).obj P).P.X) :
    point D.hom Q.pair.bundle.X _ (pairPoint i j M p ≫ v.right.e.iso.hom) ≫ Q.liftField =
      P.referencePoint i j p ≫ P.liftField := by
  have z := realized_field i j Q.fixedField f v p
  refine z.trans ?_
  unfold referencePoint
  rw [Category.assoc, ← point_map]
  rfl

/-- Stabilizer evaluation at the reference field gives the auxiliary action
at the puncture of every realization with that field. -/
lemma realized_action {M : P.DiscModification i j} (f : (r₀).obj P ⟶ (r₀).obj Q)
    (v : M ⟶ directPair i j Q.fixedField f) (p : Over.mk i.left ⟶ ((r₀).obj P).P.X)
    {T : Over D.left} (t : T ⟶ Over.mk j.left) (y : T ⟶ ((baseChange D.hom).obj J₀).X)
    (g : T ⟶ ((baseChange D.hom).obj G₀).X)
    (hg : point D.hom (G₀).X T g =
      P.evaluate E ((Over.map D.hom).map t ≫ P.referencePoint i j p)
        (point D.hom (J₀).X T y)⁻¹) :
    (Q.restrictedAction E D.hom).act y (t ≫ pairPoint i j M p ≫ v.right.e.iso.hom) =
      g • (t ≫ pairPoint i j M p ≫ v.right.e.iso.hom) := by
  let q := pairPoint i j M p ≫ v.right.e.iso.hom
  have he : point D.hom Q.pair.bundle.X T (t ≫ q) ≫ Q.liftField =
      ((Over.map D.hom).map t ≫ P.referencePoint i j p) ≫ P.liftField := by
    unfold point
    rw [(Over.mapPullbackAdj D.hom).homEquiv_naturality_left_symm t, Category.assoc,
      Category.assoc]
    exact congrArg ((Over.map D.hom).map t ≫ ·) (P.realized_liftField Q i j f v p)
  let _ := Q.action E
  apply (point D.hom Q.pair.bundle.X T).injective
  refine (point_smul D.hom J₀ Q.pair.bundle.X y (t ≫ q)).trans ?_
  refine Eq.trans ?_ (point_smul D.hom G₀ Q.pair.bundle.X g (t ≫ q)).symm
  symm
  apply P.action_eq_of_liftField E Q _ _ he
  rw [P.action_apply, translate, hg]

end HiggsFiber
end Langlands.Ngo.Hitchin
