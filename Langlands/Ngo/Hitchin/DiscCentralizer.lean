import Langlands.Ngo.Hitchin.GerbeFrames
import Langlands.GroupScheme.Loop.SpringerCentralizer

/-! # The Springer datum of the twisted characteristic fibre on a disc -/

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
local notation "R₀" => Over.map u

/-- On an arbitrary test over a restriction of the curve family, recover the
original group point by two base change adjunctions. -/
def originalGroup (G : GroupScheme X.left) (W : Over T) (u : T ⟶ (family X S).left) :
    (W ⟶ ((baseChange u).obj (familyGroup X G S)).X) ≃* ((F₀).obj ((Over.map u).obj W) ⟶ G.X) :=
  (baseChangePointsEquiv u (familyGroup X G S) W).trans
    (baseChangePointsEquiv (family X S).hom G _)

theorem originalGroup_comp (f : W' ⟶ W) (x : W ⟶ ((baseChange u).obj G₀).X) :
    originalGroup G W' u (f ≫ x) = (F₀).map ((R₀).map f) ≫ originalGroup G W u x := by
  unfold originalGroup
  simp only [MulEquiv.trans_apply, baseChangePointsEquiv_naturality]

/-- Restrict the actual stabilizer evaluation to every field over the parameter. -/
def fieldEvaluation (z : W ⟶ (Over.pullback u).obj Z₀) :
    (W ⟶ ((baseChange u).obj J₀).X) →* (W ⟶ ((baseChange u).obj G₀).X) :=
  (originalGroup G W u).symm.toMonoidHom.comp
    ((E.eval _ _ (originalField_char z).symm).comp
      ((baseChangePointsEquiv u J₀ W).trans (baseChangePointsEquiv a.left J.toGrp _)).toMonoidHom)

lemma fieldEvaluation_spec (z : W ⟶ (Over.pullback u).obj Z₀)
    (j : W ⟶ ((baseChange u).obj J₀).X) :
    originalGroup G W u (fieldEvaluation E z j) = E.eval _ _ (originalField_char z).symm
      (baseChangePointsEquiv a.left J.toGrp _ (baseChangePointsEquiv u J₀ W j)) :=
  MulEquiv.apply_symm_apply _ _

lemma fieldEvaluation_natural (f : W' ⟶ W) (z : W ⟶ (Over.pullback u).obj Z₀)
    (j : W ⟶ ((baseChange u).obj J₀).X) :
    fieldEvaluation E (f ≫ z) (f ≫ j) = f ≫ fieldEvaluation E z j := by
  apply (originalGroup G W' u).injective
  rw [originalGroup_comp, fieldEvaluation_spec, fieldEvaluation_spec]
  symm
  apply E.naturality _ _ _ _ _ _ _ _ _ (originalField_comp f z).symm
  rw [baseChangePointsEquiv_naturality, baseChangePointsEquiv_naturality]
  rfl

lemma fieldEvaluation_fixes (z : W ⟶ (Over.pullback u).obj Z₀)
    (j : W ⟶ ((baseChange u).obj J₀).X) :
    fieldEvaluation E z j • z = z := by
  apply (point u Z₀ W).injective
  apply project_injective χ a
  change originalField h (fieldEvaluation E z j • z) = originalField h z
  rw [originalField_smul]
  change SchemeAction.act (H := G) b (originalGroup G W u (fieldEvaluation E z j)) _ = _
  rw [fieldEvaluation_spec]
  exact E.fixed _ _ _ _

lemma fieldEvaluation_conjugate (g : W ⟶ ((baseChange u).obj G₀).X)
    (z : W ⟶ (Over.pullback u).obj Z₀) (j : W ⟶ ((baseChange u).obj J₀).X) :
    fieldEvaluation E (g • z) j = g * fieldEvaluation E z j * g⁻¹ := by
  apply (originalGroup G W u).injective
  rw [map_mul, map_mul, map_inv, fieldEvaluation_spec, fieldEvaluation_spec]
  have hc := (originalField_char (g • z)).symm.trans (congrArg (· ≫ χ) (originalField_smul g z))
  refine Eq.trans ?_ (E.conjugate _ _ _ (originalField_char z).symm hc _)
  exact (Category.id_comp _).symm.trans (E.naturality (𝟙 _) _ _ _ _ _ _ _ _
    ((Category.id_comp _).trans (originalField_smul g z)) (Category.id_comp _))

end HiggsFiber

namespace DiscLoop
open HiggsFiber

variable {k : CommRingCat.{u}} {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  {u : Spec (CommRingCat.of (PowerSeries k)) ⟶ (family X S).left}
  (r : 𝟙_ _ ⟶ (Over.pullback u).obj (fieldSpace a χ h)) (O : V.left.Opens)

local notation "Z₀" => fieldSpace a χ h
local notation "G₀" => familyGroup X G S
local notation "J₀" => CommGroupScheme.toGrp (centralizer X J a)

/-- Work directly over the disc with the twisted fixed field space. The open
is pulled back from the original bundle of fields. -/
def fixedDatum : SpringerDatum (k := k) ((baseChange u).obj G₀) where
  V := (Over.pullback u).obj Z₀
  gamma := r
  regular := (originalField h (𝟙 ((Over.pullback u).obj Z₀))).left ⁻¹ᵁ O

/-- The characteristic equation already holds on the entire space of the datum,
so the remaining invariant map is terminal. -/
def fixedCentralizer : (fixedDatum r O).CentralizerFamily ((baseChange u).obj J₀) (toUnit _) where
  invariant _ _ := Subsingleton.elim _ _
  eval z _ := fieldEvaluation E z
  fixes z _ j := fieldEvaluation_fixes E z j
  natural t z _ _ j := fieldEvaluation_natural E t z j
  conjugate g z _ _ j := fieldEvaluation_conjugate E g z j

lemma fixedCentralizer_hom {W : Over (Spec (CommRingCat.of (PowerSeries k)))}
    (j : W ⟶ ((baseChange u).obj J₀).X) :
    j ≫ (fixedCentralizer E r O).hom.hom.hom = fieldEvaluation E (toUnit W ≫ r) j := by
  unfold SpringerDatum.CentralizerFamily.hom
  rw [comp_homOfPoints]
  rfl

lemma fixed_extends : (fixedDatum r O).Extends (fixedCentralizer E r O).hom := by
  have : IsSeparated (𝟙_ (Over (Spec (CommRingCat.of (PowerSeries k))))).hom :=
    inferInstanceAs (IsSeparated (𝟙 (Spec (CommRingCat.of (PowerSeries k)))))
  intro A x s
  exact (fixedCentralizer E r O).hom_extends x s

end DiscLoop
end Langlands.Ngo.Hitchin
