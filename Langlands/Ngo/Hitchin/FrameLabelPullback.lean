import Langlands.Ngo.Hitchin.FramingAction
import Langlands.Ngo.Hitchin.FramePresentation

/-! # Pullback of the scalar of a change of frame -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.FppfTorsor.ArrowDescent
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

namespace Langlands.Ngo.Hitchin
namespace FramedTorsor

private lemma pull_frame_smul {S T : Scheme.{u}} {H : GroupScheme S} {K : GroupScheme T}
    (P : FppfTorsor H) (b : T ⟶ S) {A : Over T} {B : Over S}
    (j : (Over.map b).obj A ⟶ B) (e : (GroupScheme.baseChange b).obj H ≅ K)
    (g : B ⟶ H.X) (g' : A ⟶ K.X) (y : B ⟶ P.X)
    (hg : baseChangePointsEquiv b H A (g' ≫ e.inv.hom.hom) = j ≫ g) :
    g' • (show A ⟶ ((P.pullback b).changeGroup e).X from
      (P.pullbackPointsEquiv b A).symm (j ≫ y)) =
      (P.pullbackPointsEquiv b A).symm (j ≫ (g • y)) := by
  rw [changeGroup_smul]
  apply (P.pullbackPointsEquiv b A).injective
  rw [pullbackPointsEquiv_smul, hg, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    ModObj.comp_smul]

variable {S : Scheme.{u}} (G : GroupScheme S) {U V : Over S}
  {A : Over U.left} {B : Over V.left} (f : U ⟶ V)
  (i : A.left ⟶ B.left) (hi : i ≫ B.hom = A.hom ≫ f.left)
  (P Q : Fiber G V B)

/-- A square of marks transports the action if the two scalars have the
same projection to the original group. -/
theorem restrict_frame_smul (g : B ⟶ ((GroupScheme.baseChange V.hom).obj G).X)
    (g' : A ⟶ ((GroupScheme.baseChange U.hom).obj G).X)
    (hg : g'.left ≫ Limits.pullback.fst G.X.hom U.hom =
      i ≫ g.left ≫ Limits.pullback.fst G.X.hom V.hom) :
    g' • (restrictObj G f i hi P).frame = (restrictObj G f i hi (g • P)).frame := by
  let j : (Over.map f.left).obj A ⟶ B := Over.homMk i hi
  let e := groupComparison G f
  have h : baseChangePointsEquiv f.left ((GroupScheme.baseChange V.hom).obj G) A
      (g' ≫ e.inv.hom.hom) = j ≫ g := by
    apply group_ext
    simp only [baseChangePointsEquiv_left, Over.comp_left, Category.assoc, e, groupComparison,
      Descent.pullbackComparison_inv_fst]
    exact hg
  exact pull_frame_smul P.torsor f.left j e g g' P.frame h

theorem scalar_restrict (e : P.torsor ⟶ Q.torsor)
    (g' : A ⟶ ((GroupScheme.baseChange U.hom).obj G).X)
    (hg : g'.left ≫ Limits.pullback.fst G.X.hom U.hom =
      i ≫ (P.scalar Q e).left ≫ Limits.pullback.fst G.X.hom V.hom) :
    (restrictObj G f i hi P).scalar (restrictObj G f i hi Q) ((reindex G f).map e) = g' := by
  rw [scalar_eq_iff, restrict_frame_smul G f i hi P _ g' hg]
  let a : P.scalar Q e • P ⟶ Q := ⟨e, (P.scalar_eq_iff Q e _).mp rfl⟩
  exact ((restrict G (A := A) (B := B) f i hi).map a).comm

end FramedTorsor

private theorem MarkedTests.factor_pullHom {B S : Scheme.{u}} (D : MarkedTests B S)
    {T U V W : Over B} (P : D.Framed T) (R : D.Framed W) (a : U ⟶ T) (b : U ⟶ W)
    (e : D.forget (D.restrict a P) ⟶ D.forget (D.restrict b R))
    (g : V ⟶ U) (r : V ⟶ T) (s : V ⟶ W) (h : g ≫ a = r) (k : g ≫ b = s) :
    ∃ (i : D.forget (D.restrict r P) ⟶ D.forget (D.restrict g (D.restrict a P)))
      (j : D.forget (D.restrict g (D.restrict b R)) ⟶ D.forget (D.restrict s R)),
      D.Preserves (D.restrict r P) (D.restrict g (D.restrict a P)) i ∧
      D.Preserves (D.restrict g (D.restrict b R)) (D.restrict s R) j ∧
      @pullHom _ _ D.F T W (D.forget P) (D.forget R) U a b e V g r s h k =
        i ≫ (D.F.map g.op.toLoc).toFunctor.map e ≫ j :=
  ⟨_, _, D.preserves_compare_symm g a r h P, D.preserves_compare g b s k R, rfl⟩

namespace RigidifiedRepresentation
open Framing

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  {T U : Over (Spec (.of Ω))} (P Q : rigidifiedFiber X J p x T)

local notation "D" => markedParameterTests X J p x
local notation "M" => markedGroup X J p x

/-- The label on the arrows of the parameter stack, before passing to the
Čech groupoid of a chosen atlas. -/
def label (e : (D).forget P ⟶ (D).forget Q) : T ⟶ (M).X :=
  frameLabel P Q (lower e)

theorem label_map (b : U ⟶ T) (e : (D).forget P ⟶ (D).forget Q) :
    label ((D).restrict b P) ((D).restrict b Q) (((D).F.map b.op.toLoc).toFunctor.map e) =
      b ≫ label P Q e := by
  apply (frameScalar X J p x U).injective
  unfold label frameLabel
  rw [MulEquiv.apply_symm_apply]
  refine FramedTorsor.scalar_restrict J.toGrp (A := testMark X x U) (B := testMark X x T)
    ((parameterTests X p).map b) b.left (testMark_natural X p x b) P Q (lower e)
    (frameScalar X J p x U (b ≫ frameLabel P Q (lower e))) ?_
  let g := frameLabel P Q (lower e)
  have h : P.scalar Q (lower e) = frameScalar X J p x T g :=
    ((frameScalar X J p x T).apply_symm_apply _).symm
  rw [h]
  exact (frameEquiv_fst X J p x (b ≫ g)).trans (by
    rw [Over.comp_left, Category.assoc, ← frameEquiv_fst X J p x g]
    rfl)

@[simp] theorem label_id : label P P (𝟙 _) = 1 := frameLabel_id P

theorem label_comp (R : rigidifiedFiber X J p x T) (e : (D).forget P ⟶ (D).forget Q)
    (f : (D).forget Q ⟶ (D).forget R) :
    label P R (e ≫ f) = label Q R f * label P Q e :=
  frameLabel_comp P Q R (lower e) (lower f)

theorem label_of_preserves {e : (D).forget P ⟶ (D).forget Q}
    (h : (D).Preserves P Q e) : label P Q e = 1 := by
  apply (frameLabel_eq_iff P Q (lower e) 1).mpr
  rw [map_one, one_smul]
  exact h

private theorem label_conjugate (R S : rigidifiedFiber X J p x T)
    {i : (D).forget P ⟶ (D).forget Q} (e : (D).forget Q ⟶ (D).forget R)
    {j : (D).forget R ⟶ (D).forget S}
    (hi : (D).Preserves P Q i) (hj : (D).Preserves R S j) :
    label P S (i ≫ e ≫ j) = label Q R e := by
  rw [label_comp P Q S i (e ≫ j), label_comp Q R S e j, label_of_preserves P Q hi,
    label_of_preserves R S hj, one_mul, mul_one]

/-- On a pair of direct restrictions, pulling the arrow back with the
pseudofunctor comparisons just precomposes its scalar. -/
theorem label_pullHom {V W : Over (Spec (.of Ω))} (R : rigidifiedFiber X J p x W)
    (a : U ⟶ T) (b : U ⟶ W)
    (e : (D).forget ((D).restrict a P) ⟶ (D).forget ((D).restrict b R))
    (g : V ⟶ U) (r : V ⟶ T) (s : V ⟶ W) (h : g ≫ a = r) (k' : g ≫ b = s) :
    label ((D).restrict r P) ((D).restrict s R)
      (@pullHom _ _ (D).F T W ((D).forget P) ((D).forget R) U a b e V g r s h k') =
        g ≫ label ((D).restrict a P) ((D).restrict b R) e := by
  obtain ⟨i, j, hi, hj, he⟩ := (D).factor_pullHom P R a b e g r s h k'
  refine (congrArg (label ((D).restrict r P) ((D).restrict s R)) he).trans ?_
  have hc := label_conjugate ((D).restrict r P) ((D).restrict g ((D).restrict a P))
    ((D).restrict g ((D).restrict b R)) ((D).restrict s R)
    (((D).F.map g.op.toLoc).toFunctor.map e)
    hi hj
  exact hc.trans (label_map ((D).restrict a P) ((D).restrict b R) g e)

end RigidifiedRepresentation
end Langlands.Ngo.Hitchin
