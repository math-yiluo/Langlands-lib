import Langlands.GroupScheme.TorsorQuotientChartProof
import Langlands.AlgebraicGeometry.Stacks.PointFiberCharts

/-! # Group coordinates on the self-intersection of a quotient atlas -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry.Stacks

namespace Langlands.GroupScheme.FppfTorsor.QuotientObject

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

open private Chart.eval Chart.eval_left Chart.origin Chart.origin_projection Chart.unit_image
  from Langlands.GroupScheme.TorsorQuotientChartProof
attribute [local instance] TwistBaseChange.action

variable {S : Scheme.{u}} (G : GroupScheme S) [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  (Z : Over S) [ModObj G.X Z] {T X : Over S}

private lemma chartEval_value (Q : Fiber G Z T) (b : X ⟶ T) (a : X ⟶ Z)
    (e : restrict G Z a (chart G Z) ≅ restrict G Z b Q) :
    (Chart.eval G Z Q b ⟨a, e⟩).left ≫ Q.a.hom.left ≫ Limits.pullback.fst Z.hom T.hom = a.left := by
  rw [Chart.eval_left, Category.assoc, Category.assoc, ← restrict_fst,
    ← Category.assoc e.hom.e.iso.hom.left, comm_left, restrict_fst,
    ← Category.assoc, Chart.origin_projection, Category.assoc, Chart.unit_image, Category.comp_id]

/-- Under the representation of the fibre of the tautological chart by the
underlying torsor, the projection to the chart is the equivariant map. -/
theorem chartFiberIso_value (Q : Fiber G Z T) {V : Over T.left} (v : V ⟶ Q.P.X) :
    (pointEquiv (chartFiberIso G Z Q) V v).1.left =
      v.left ≫ Q.a.hom.left ≫ Limits.pullback.fst Z.hom T.hom := by
  let b := (T.iteratedSliceBackward.obj V).hom
  let e := Chart.eval G Z Q b
  change (e.symm v).1.left = _
  exact (congrArg (fun f => f.left ≫ Q.a.hom.left ≫ Limits.pullback.fst Z.hom T.hom)
    (e.apply_symm_apply v).symm).trans (chartEval_value G Z Q b _ (e.symm v).2) |>.symm

local notation "F" => quotient G Z
local notation "c₀" => chart G Z
variable {V V' : Over Z.left}

/-- A triangle over the quotient chart determines a unique group element.
The element carries the first projection of the triangle to the second. -/
def chartLabel (V : Over Z.left) : PointFiberPoints F c₀ c₀ V ≃
    ((Z.iteratedSliceBackward.obj V).left ⟶ G.X) :=
  ((pointEquiv (chartFiberIso G Z c₀) V).symm.trans
    (TwistBaseChange.point Z.hom G.X V)).trans (Equiv.inv _)

private lemma chart_value (v : V ⟶ ((baseChange Z.hom).obj G).X) :
    TwistBaseChange.point Z.hom Z V (v ≫ (c₀).a.hom) =
      TwistBaseChange.point Z.hom G.X V v •
        (show (Over.map Z.hom).obj V ⟶ Z from (Z.iteratedSliceBackward.obj V).hom) := by
  let : Flat ((baseChange Z.hom).obj G).X.hom :=
    inferInstanceAs (Flat (Limits.pullback.snd G.X.hom Z.hom))
  let : LocallyOfFinitePresentation ((baseChange Z.hom).obj G).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (Limits.pullback.snd G.X.hom Z.hom))
  change TwistBaseChange.point Z.hom Z V
    (v ≫ (orbit ((baseChange Z.hom).obj G) (tautologicalSection Z)).a.hom) = _
  rw [comp_orbit, TwistBaseChange.point_smul Z.hom G]
  congr 1
  rw [(Over.mapPullbackAdj Z.hom).homEquiv_naturality_left_symm,
    tautologicalSection, Equiv.apply_symm_apply]
  exact Over.OverMorphism.ext (Category.comp_id V.hom)

theorem chartLabel_smul (c : PointFiberPoints F c₀ c₀ V) :
    chartLabel G Z V c • c.1 = (Z.iteratedSliceBackward.obj V).hom := by
  obtain ⟨v, rfl⟩ := (pointEquiv (chartFiberIso G Z c₀) V).surjective c
  simp only [chartLabel, Equiv.trans_apply, Equiv.symm_apply_apply]
  change (TwistBaseChange.point Z.hom G.X V v)⁻¹ •
    (show (Over.map Z.hom).obj V ⟶ Z from (pointEquiv (chartFiberIso G Z c₀) V v).1) = _
  rw [inv_smul_eq_iff, ← chart_value G Z v]
  apply Over.OverMorphism.ext
  rw [chartFiberIso_value]
  change _ = (v.left ≫ (c₀).a.hom.left) ≫ Limits.pullback.fst Z.hom Z.hom
  rw [Category.assoc]

local notation "res" => Langlands.CategoryTheory.PseudofunctorPointFiber.restrict F c₀ c₀

private lemma symm_natural {P : Over Z.left}
    (e : (Langlands.AlgebraicGeometry.AlgebraicSpace.schemeYoneda Z.left).obj P ≅
      pointFiberPresheaf F c₀ c₀)
    (q : V' ⟶ V) (c : PointFiberPoints F c₀ c₀ V) :
    (pointEquiv e V').symm (res (Z.iteratedSliceBackward.map q) c) =
      q ≫ (pointEquiv e V).symm c := by
  apply (pointEquiv e V').injective
  rw [Equiv.apply_symm_apply, pointEquiv_comp, Equiv.apply_symm_apply]

theorem chartLabel_natural (q : V' ⟶ V) (c : PointFiberPoints F c₀ c₀ V) :
    chartLabel G Z V' (res (Z.iteratedSliceBackward.map q) c) =
      (Z.iteratedSliceBackward.map q).left ≫ chartLabel G Z V c := by
  let e := chartFiberIso G Z c₀
  change (TwistBaseChange.point Z.hom G.X V'
    ((pointEquiv e V').symm (res (Z.iteratedSliceBackward.map q) c)))⁻¹ =
    (Over.map Z.hom).map q ≫ (TwistBaseChange.point Z.hom G.X V ((pointEquiv e V).symm c))⁻¹
  rw [symm_natural G Z e q c, GrpObj.comp_inv]
  exact congrArg Inv.inv ((Over.mapPullbackAdj Z.hom).homEquiv_naturality_left_symm q
    ((pointEquiv (chartFiberIso G Z c₀) V).symm c))

end Langlands.GroupScheme.FppfTorsor.QuotientObject
