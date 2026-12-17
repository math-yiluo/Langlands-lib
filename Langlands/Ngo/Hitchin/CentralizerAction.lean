import Langlands.Ngo.Hitchin.TwistedStabilizer
import Langlands.Ngo.Hitchin.HiggsStack
import Langlands.Ngo.Hitchin.Picard
import Langlands.GroupScheme.TorsorTwistPullback

/-! # The centralizer action on the torsor of a Higgs pair -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor.TwistBaseChange
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.HiggsFiber

open scoped HiggsPair

variable {B : Scheme.{u}} {X : Over B} {S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (A : StabilizerEvaluation (G := G) b χ J.toGrp) (P : HiggsFiber X a χ h)
  {W W' : Over (family X S).left}

/-- The Higgs pair underlying a point in a fixed fibre. -/
abbrev pair : Higgs X G V S := Subtype.val P

theorem parameter : characteristicParameter X χ h P.pair = a := Subtype.property P

/-- Value of the field on a local section of the torsor. -/
abbrev fieldAt (r : W ⟶ P.pair.bundle.X) : (Over.map (family X S).hom).obj W ⟶ V :=
  point (family X S).hom V W (r ≫ P.pair.fieldMap.hom)

/-- The parameter over a test of the curve family. -/
abbrev parameterAt (a : Parameter X C S) (W : Over (family X S).left) :
    (Over.map (family X S).hom).obj W ⟶ C := testProjection (family X S) W ≫ a

theorem parameterAt_eq (r : W ⟶ P.pair.bundle.X) :
    parameterAt a W = P.fieldAt r ≫ χ := by
  have he := characteristicParameter_fac X χ h P.pair
  rw [P.parameter] at he
  ext1
  change W.hom ≫ a.left = (r.left ≫ P.pair.fieldMap.hom.left) ≫
    pullback.fst V.hom (family X S).hom ≫ χ.left
  rw [← Over.w r, Category.assoc, he, Category.assoc]

theorem fieldAt_natural (p : W' ⟶ W) (r : W ⟶ P.pair.bundle.X) :
    (Over.map (family X S).hom).map p ≫ P.fieldAt r = P.fieldAt (p ≫ r) := by
  unfold fieldAt
  rw [Category.assoc]
  exact ((Over.mapPullbackAdj (family X S).hom).homEquiv_naturality_left_symm p _).symm

theorem fieldAt_smul (g : W ⟶ (familyGroup X G S).X) (r : W ⟶ P.pair.bundle.X) :
    P.fieldAt (g • r) = SchemeAction.act (H := G) b (baseChangePointsEquiv (family X S).hom G W g) (P.fieldAt r) := by
  unfold fieldAt
  rw [P.pair.fieldMap.equivariant]
  exact point_smul (family X S).hom G V g _

/-- `J_a` evaluated at the field in the frame `r` of the bundle. -/
def evaluate (r : W ⟶ P.pair.bundle.X) :
    (W ⟶ (centralizer X J a).X) →* (W ⟶ (familyGroup X G S).X) :=
  (baseChangePointsEquiv (family X S).hom G W).symm.toMonoidHom.comp
    ((A.eval _ _ (P.parameterAt_eq r)).comp (baseChangePointsEquiv a.left J.toGrp W).toMonoidHom)

theorem evaluate_spec (r : W ⟶ P.pair.bundle.X) (j : W ⟶ (centralizer X J a).X) :
    baseChangePointsEquiv (family X S).hom G W (P.evaluate A r j) =
      A.eval _ _ (P.parameterAt_eq r) (baseChangePointsEquiv a.left J.toGrp W j) :=
  MulEquiv.apply_symm_apply _ _

theorem evaluate_naturality (p : W' ⟶ W) (r : W ⟶ P.pair.bundle.X)
    (j : W ⟶ (centralizer X J a).X) :
    p ≫ P.evaluate A r j = P.evaluate A (p ≫ r) (p ≫ j) := by
  apply (baseChangePointsEquiv (family X S).hom G W').injective
  rw [baseChangePointsEquiv_naturality, P.evaluate_spec, P.evaluate_spec]
  apply A.naturality _ _ _ _ _ _ _ _ _ (P.fieldAt_natural p r)
  exact congrArg Over.Hom.left (baseChangePointsEquiv_naturality a.left J.toGrp p j).symm

theorem evaluate_field (r : W ⟶ P.pair.bundle.X) (j : W ⟶ (centralizer X J a).X) :
    (P.evaluate A r j • r) ≫ P.pair.fieldMap.hom = r ≫ P.pair.fieldMap.hom := by
  apply (point (family X S).hom V W).injective
  change P.fieldAt _ = P.fieldAt _
  rw [P.fieldAt_smul, P.evaluate_spec]
  exact A.fixed _ _ _ _

theorem evaluate_conjugate (g : W ⟶ (familyGroup X G S).X) (r : W ⟶ P.pair.bundle.X)
    (j : W ⟶ (centralizer X J a).X) :
    P.evaluate A (g • r) j = g * P.evaluate A r j * g⁻¹ := by
  apply (baseChangePointsEquiv (family X S).hom G W).injective
  rw [map_mul, map_mul, map_inv, P.evaluate_spec, P.evaluate_spec]
  have hc := (P.parameterAt_eq (g • r)).trans (congrArg (· ≫ χ) (P.fieldAt_smul g r))
  refine Eq.trans ?_ (A.conjugate _ _ _ (P.parameterAt_eq r) hc _)
  exact (Category.id_comp _).symm.trans (A.naturality (𝟙 _) _ _ _ _ _ _ _ _
    ((Category.id_comp _).trans (P.fieldAt_smul g r)) (Category.id_comp _))

/-- The inverse evaluation on the second factor of the diagonal quotient
of two left torsors. -/
def translate (j : W ⟶ (centralizer X J a).X) (r : W ⟶ P.pair.bundle.X) : W ⟶ P.pair.bundle.X :=
  P.evaluate A r j⁻¹ • r

theorem translate_commute (j : W ⟶ (centralizer X J a).X) (g : W ⟶ (familyGroup X G S).X)
    (r : W ⟶ P.pair.bundle.X) : P.translate A j (g • r) = g • P.translate A j r := by
  unfold translate
  rw [P.evaluate_conjugate, ← mul_smul, inv_mul_cancel_right, mul_smul]

theorem translate_mul (i j : W ⟶ (centralizer X J a).X) (r : W ⟶ P.pair.bundle.X) :
    P.translate A (i * j) r = P.translate A i (P.translate A j r) := by
  change _ = P.translate A i (P.evaluate A r j⁻¹ • r)
  rw [P.translate_commute]
  unfold translate
  rw [mul_inv_rev, map_mul, mul_smul]

theorem translate_field (j : W ⟶ (centralizer X J a).X) (r : W ⟶ P.pair.bundle.X) :
    P.translate A j r ≫ P.pair.fieldMap.hom = r ≫ P.pair.fieldMap.hom :=
  P.evaluate_field A r j⁻¹

theorem translate_naturality (p : W' ⟶ W) (j : W ⟶ (centralizer X J a).X)
    (r : W ⟶ P.pair.bundle.X) : p ≫ P.translate A j r = P.translate A (p ≫ j) (p ≫ r) := by
  unfold translate
  rw [ModObj.comp_smul, P.evaluate_naturality, GrpObj.comp_inv]

/-- The action morphism of `J_a` on the total space of the Higgs bundle. -/
def actionHom : (centralizer X J a).X ⊗ P.pair.bundle.X ⟶ P.pair.bundle.X :=
  P.translate A (fst _ _) (snd _ _)

theorem actionHom_apply (j : W ⟶ (centralizer X J a).X) (r : W ⟶ P.pair.bundle.X) :
    lift j r ≫ P.actionHom A = P.translate A j r := by
  rw [actionHom, P.translate_naturality, lift_fst, lift_snd]

/-- This action is used on the second factor when twisting a pair by a left `J_a`-torsor. -/
@[instance_reducible] def action : SchemeAction (centralizer X J a).toGrp P.pair.bundle.X :=
  schemeActionOfPointLaws (H := (centralizer X J a).toGrp) (P.actionHom A)
    (by
      intro W r
      rw [P.actionHom_apply, translate, inv_one, map_one, one_smul])
    (by
      intro W i j r
      rw [P.actionHom_apply, P.actionHom_apply, P.actionHom_apply, P.translate_mul])

theorem action_apply (j : W ⟶ (centralizer X J a).X) (r : W ⟶ P.pair.bundle.X) :
    (P.action A).act j r = P.translate A j r := P.actionHom_apply A j r

theorem action_commute (j : W ⟶ (centralizer X J a).X) (g : W ⟶ (familyGroup X G S).X)
    (r : W ⟶ P.pair.bundle.X) : (P.action A).act j (g • r) = g • (P.action A).act j r := by
  rw [P.action_apply, P.translate_commute, P.action_apply]

theorem action_field (j : W ⟶ (centralizer X J a).X) (r : W ⟶ P.pair.bundle.X) :
    (P.action A).act j r ≫ P.pair.fieldMap.hom = r ≫ P.pair.fieldMap.hom := by
  rw [P.action_apply, P.translate_field]

variable {P} {Q : HiggsFiber X a χ h}

/-- Every isomorphism of pairs in the fibre preserves this evaluation. -/
theorem evaluate_map (v : P.pair ⟶ Q.pair) (r : W ⟶ P.pair.bundle.X)
    (j : W ⟶ (centralizer X J a).X) :
    Q.evaluate A (r ≫ v.bundleMap.iso.hom) j = P.evaluate A r j := by
  apply (baseChangePointsEquiv (family X S).hom G W).injective
  rw [Q.evaluate_spec, P.evaluate_spec]
  have hx : Q.fieldAt (r ≫ v.bundleMap.iso.hom) = P.fieldAt r := by
    unfold fieldAt
    rw [Category.assoc, v.comm]
  exact (Category.id_comp _).symm.trans (A.naturality (𝟙 _) _ _ _ _ _ _ _ _
    ((Category.id_comp _).trans hx) (Category.id_comp _))

theorem action_compatible (v : P.pair ⟶ Q.pair) :
    letI := P.action A
    letI := Q.action A
    FppfTorsor.TwistedTorsor.Compatible (centralizer X J a).toGrp v.bundleMap := by
  intro W j r
  change (P.action A).act j r ≫ v.bundleMap.iso.hom = (Q.action A).act j (r ≫ v.bundleMap.iso.hom)
  rw [P.action_apply, Q.action_apply, translate, translate, evaluate_map A v, v.bundleMap.equivariant]

end Langlands.Ngo.Hitchin.HiggsFiber
