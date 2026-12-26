import Langlands.Ngo.Hitchin.DiscCentralizer
import Langlands.Ngo.Hitchin.DiscLoopAction
import Langlands.GroupScheme.TorsorSectionBaseChange

/-! # Comparing the restricted centralizer evaluation with the reference pair -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme.SchemeAction.InvariantPullback
open CategoryTheory.Limits

namespace Langlands.Ngo.Hitchin
open TwistBaseChange
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

attribute [local instance] TwistBaseChange.action
namespace HiggsFiber

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  {T : Scheme.{u}} {u : T ⟶ (family X S).left} {W W' : Over T}

local notation "Z₀" => fieldSpace a χ h
local notation "G₀" => familyGroup X G S
local notation "J₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "F₀" => Over.map (Over.hom (family X S))

variable (P : HiggsFiber X a χ h) {L : Over (family X S).left}

/-- A frame giving the restricted field has the same evaluation. -/
lemma fieldEvaluation_at (z : W ⟶ (Over.pullback u).obj Z₀) (f : L ⟶ (Over.map u).obj W)
    (r : L ⟶ P.pair.bundle.X) (hr : f ≫ point u Z₀ W z = r ≫ P.liftField)
    (j : W ⟶ ((baseChange u).obj J₀).X) :
    f ≫ point u (G₀).X W (fieldEvaluation E z j) =
      P.evaluate E r (f ≫ point u (J₀).X W j) := by
  have hz : (F₀).map f ≫ originalField h z = P.fieldAt r := by
    unfold fieldAt
    rw [← P.liftField_fac, ← Category.assoc, ← hr]
    unfold fieldInclusion
    rw [(Over.mapPullbackAdj (family X S).hom).homEquiv_naturality_left_symm,
      Equiv.apply_symm_apply]
    unfold originalField SchemeAction.InvariantPullback.project
    rw [Functor.map_comp, Category.assoc]
  apply (baseChangePointsEquiv (family X S).hom G L).injective
  rw [baseChangePointsEquiv_naturality, P.evaluate_spec]
  change (F₀).map f ≫ originalGroup G W u (fieldEvaluation E z j) = _
  rw [fieldEvaluation_spec]
  apply E.naturality _ _ _ _ _ _ _ _ _ hz
  rw [baseChangePointsEquiv_naturality]
  rfl

end HiggsFiber

namespace DiscLoop
open HiggsFiber

section Comparison
variable {S T R : Scheme.{u}} (d : T ⟶ S) (b : R ⟶ T) (u : R ⟶ S) (e : b ≫ d = u)

/-- The comparison of the two test objects over the curve family. -/
def leg (W : Over R) : (Over.map u).obj W ⟶ (Over.map d).obj ((Over.map b).obj W) :=
  Langlands.GroupScheme.FppfTorsor.SectionMap.reindex (a := d) b u e W

lemma leg_natural {W T' : Over R} (t : W ⟶ T') :
    leg d b u e W ≫ (Over.map d).map ((Over.map b).map t) =
      (Over.map u).map t ≫ leg d b u e T' :=
  Over.OverMorphism.ext ((Category.id_comp t.left).trans (Category.comp_id _).symm)

lemma leg_group (G : GroupScheme S) {W : Over R}
    (j : W ⟶ ((baseChange b).obj ((baseChange d).obj G)).X) :
    point u G.X W (j ≫ (Descent.pullbackComparison d b u e G).hom.hom.hom) =
      leg d b u e W ≫ point d G.X _ (point b ((baseChange d).obj G).X W j) := by
  apply Over.OverMorphism.ext
  change (j.left ≫ (Descent.pullbackComparison d b u e G).hom.hom.hom.left) ≫
    pullback.fst G.X.hom u = 𝟙 _ ≫ (j.left ≫ pullback.fst _ _) ≫ pullback.fst G.X.hom d
  rw [Category.assoc, Descent.pullbackComparison_hom_fst, Category.id_comp, Category.assoc]

lemma leg_field (Z : Over S) {W : Over R}
    (z : W ⟶ (Over.pullback b).obj ((Over.pullback d).obj Z)) :
    point u Z W (z ≫ (QuotientObject.targetComparison Z d b u e).hom) =
      leg d b u e W ≫ point d Z _ (point b ((Over.pullback d).obj Z) W z) := by
  apply Over.OverMorphism.ext
  change (z.left ≫ (QuotientObject.targetComparison Z d b u e).hom.left) ≫
    pullback.fst Z.hom u = 𝟙 _ ≫ (z.left ≫ pullback.fst _ _) ≫ pullback.fst Z.hom d
  rw [Category.assoc, QuotientObject.targetComparison_fst, Category.id_comp, Category.assoc]

end Comparison

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (E : StabilizerEvaluation (G := G) b χ J.toGrp) (P : HiggsFiber X a χ h)
  {d : Spec (CommRingCat.of (PowerSeries k)) ⟶ (family X S).left}
  {u : (discSpec A).left ⟶ (family X S).left} (e : (discSpec A).hom ≫ d = u)
  (r : 𝟙_ _ ⟶ (Over.pullback d).obj (fieldSpace a χ h)) (O : V.left.Opens)

local notation "Z₀" => fieldSpace a χ h
local notation "G₀" => familyGroup X G S
local notation "J₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "σ" => Over.hom (discSpec A)
local notation "λ₀" => leg d σ u e
local notation "θ₀" => SpringerDatum.CentralizerFamily.hom (fixedCentralizer E r O)
local notation "b₀" => Descent.pullbackComparison d σ u e

/-- After changing coefficients on the disc, equality of the prescribed fields
identifies the two homomorphisms evaluated on any test. -/
lemma reference_evaluation {W : Over (discSpec A).left}
    (p : (Over.map u).obj W ⟶ P.pair.bundle.X)
    (hp : λ₀ W ≫ point d Z₀ _ (toUnit _ ≫ r) = p ≫ P.liftField)
    (z : W ⟶ (discGroup ((baseChange d).obj J₀) A).X) :
    point u (G₀).X W ((z ≫ ((baseChange σ).map θ₀).hom.hom)⁻¹ ≫ (b₀ G₀).hom.hom.hom) =
      P.evaluate E p (point u (J₀).X W (z ≫ (b₀ J₀).hom.hom.hom))⁻¹ := by
  rw [GrpObj.inv_comp, map_inv (P.evaluate E p)]
  refine (map_inv (baseChangePointsEquiv u G₀ W) _).trans
    (congrArg (fun v : (Over.map u).obj W ⟶ (G₀).X => v⁻¹) ?_)
  change point u (G₀).X W ((z ≫ ((baseChange σ).map θ₀).hom.hom) ≫
    (b₀ G₀).hom.hom.hom) = _
  refine (leg_group d σ u e G₀ (z ≫ ((baseChange σ).map θ₀).hom.hom)).trans ?_
  refine Eq.trans ?_ (congrArg (P.evaluate E p) (leg_group d σ u e J₀ z).symm)
  refine Eq.trans ?_ (P.fieldEvaluation_at E _ _ p hp
    (point σ ((baseChange d).obj J₀).X W z))
  exact congrArg (fun g => λ₀ W ≫ point d (G₀).X _ g)
    ((point_map σ (θ₀).hom.hom z).trans (fixedCentralizer_hom E r O _))

end DiscLoop
end Langlands.Ngo.Hitchin
