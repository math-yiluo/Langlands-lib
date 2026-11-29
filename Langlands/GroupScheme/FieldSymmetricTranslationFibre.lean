import Langlands.GroupScheme.SymmetricTranslationFamily
import Langlands.GroupScheme.FieldSymmetricTranslationPower
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicBundleMumfordProof

/-! # Torsion of the symmetric translation class over a parameter field -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.PointTopology
open Langlands.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.GroupScheme.SymmetricTranslationFamily

local notation "Pic" => LineBundle.IsoClasses pullbackTensorComparisonIsIso
local notation "pull" => LineBundle.pullbackHom pullbackTensorComparisonIsIso
local notation "cls" => LineBundle.isoClass pullbackTensorComparisonIsIso

variable {S T : Scheme.{u}} (G : GroupScheme S) {X A : Over S}

/-- A point of the parameter scheme over the chosen map of bases. -/
def parameterPoint (b : T ⟶ S) (p : T ⟶ A.left) (hp : p ≫ A.hom = b) :
    Over.mk (𝟙 T) ⟶ (Over.pullback b).obj A :=
  Over.homMk (pullback.lift p (𝟙 _) (by rw [hp, Category.id_comp])) (pullback.lift_snd ..)

@[reassoc (attr := simp)]
theorem parameterPoint_fst (b : T ⟶ S) (p : T ⟶ A.left) (hp : p ≫ A.hom = b) :
    (parameterPoint b p hp).left ≫ pullback.fst A.hom b = p := pullback.lift_fst ..

theorem parameterPoint_unit (b : T ⟶ S) (i : A ⟶ G.X)
    (e : Over.mk (𝟙 S) ⟶ A) (he : e ≫ i = η[G.X]) :
    parameterPoint b (b ≫ e.left) (by
      rw [Category.assoc, Over.w e]
      exact Category.comp_id _) ≫ (Over.pullback b).map i =
        η[((baseChange b).obj G).X] := by
  let H := (baseChange b).obj G
  let e' := parameterPoint b (b ≫ e.left) (by
    rw [Category.assoc, Over.w e]
    exact Category.comp_id _)
  have hE : η[H.X] = (1 : (𝟙_ (Over T)) ⟶ H.X) := by
    rw [Hom.one_def, toUnit_unit, Category.id_comp]
  have hG : η[G.X] = (1 : (𝟙_ (Over S)) ⟶ G.X) := by
    rw [Hom.one_def, toUnit_unit, Category.id_comp]
  change e' ≫ (Over.pullback b).map i = η[H.X]
  apply (baseChangeBasePointsEquiv b G).injective
  rw [hE, map_one]
  apply Over.OverMorphism.ext
  rw [baseChangeBasePointsEquiv_left, Over.comp_left, Category.assoc]
  have hi : ((Over.pullback b).map i).left ≫ pullback.fst G.X.hom b =
      pullback.fst A.hom b ≫ i.left := pullback.lift_fst ..
  rw [hi, parameterPoint_fst_assoc, Category.assoc, ← Over.comp_left, he, hG]
  rfl

/-- Evaluating the family at a point over a field gives a torsion class on a
smooth quasi-compact quasi-separated test scheme over that field. -/
theorem exists_pow_pullback_eq_one_of_field
    (k : Type u) [Field k] (b : Spec (CommRingCat.of k) ⟶ S)
    [IsSeparated A.hom] [LocallyOfFiniteType A.hom] [GeometricallyIntegral A.hom]
    (i : A ⟶ G.X) (e : Over.mk (𝟙 S) ⟶ A) (he : e ≫ i = η[G.X])
    (v : X ⟶ G.X) (L : LineBundle G.X.left)
    (p : Spec (CommRingCat.of k) ⟶ A.left) (hp : p ≫ A.hom = b)
    (Z : Over (Spec (CommRingCat.of k))) [Smooth Z.hom] [QuasiCompact Z.hom] [QuasiSeparated Z.hom]
    (w : (Over.map b).obj Z ⟶ space X A) (hw : w.left ≫ (parameter X A).left = Z.hom ≫ p) :
    ∃ n : ℕ, 0 < n ∧ pull w.left (familyClass G v i (cls L)) ^ n = 1 := by
  let H := (baseChange b).obj G
  let B := (Over.pullback b).obj A
  let a : RationalPoint k B := parameterPoint b p hp
  let e' : RationalPoint k B := parameterPoint b (b ≫ e.left) (by
    rw [Category.assoc, Over.w e]
    exact Category.comp_id _)
  let i' : B ⟶ H.X := (Over.pullback b).map i
  let v' : Z ⟶ H.X := (baseChangePointsEquiv b G Z).symm (w ≫ first X A ≫ v)
  let j := pullback.fst G.X.hom b
  let M := (LineBundle.pullback j).obj L
  have hv : v'.left ≫ j = w.left ≫ (first X A ≫ v).left :=
    (baseChangePointsEquiv_left b G Z v').symm.trans
      (congrArg Over.Hom.left ((baseChangePointsEquiv b G Z).apply_symm_apply _))
  have ha : w.left ≫ (parameter X A).left = Z.hom ≫ a.left ≫ pullback.fst A.hom b := by
    rw [hw, parameterPoint_fst]
  have : IsSeparated B.hom := inferInstanceAs (IsSeparated (pullback.snd A.hom b))
  have : LocallyOfFiniteType B.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd A.hom b))
  have : GeometricallyIntegral B.hom := inferInstanceAs (GeometricallyIntegral (pullback.snd A.hom b))
  obtain ⟨n, hn, ⟨f⟩⟩ := exists_symmetricTranslationPower_of_field k H B Z i' e' a
    (parameterPoint_unit G b i e he) v' M
  let Lp := (LineBundle.pullback (v' ≫ (GrpObj.mulRight (a ≫ i')).hom).left).obj M
  let Lm := (LineBundle.pullback (v' ≫ (GrpObj.mulRight (a ≫ i')).inv).left).obj M
  let L₀ := (LineBundle.pullback v'.left).obj M
  let P := LineBundle.tensor pullbackTensorComparisonIsIso Lp Lm
  let Q := LineBundle.tensor pullbackTensorComparisonIsIso L₀ L₀
  let Pn : LineBundle Z.left := ⟨tensorPow P.obj n, tensorPow_isLocallyFreeRankOne _ P n⟩
  let Qn : LineBundle Z.left := ⟨tensorPow Q.obj n, tensorPow_isLocallyFreeRankOne _ Q n⟩
  have f' : Pn.obj ≅ Qn.obj := tensorPowTensorIso Lp.obj Lm.obj n ≪≫ f ≪≫
    (tensorPowAddIso L₀.obj n n).symm ≪≫ (tensorPowTensorIso L₀.obj L₀.obj n).symm
  have hc : cls Pn = cls Qn := LineBundle.isoClass_eq_of_iso (ObjectProperty.isoMk _ f')
  have hc' : (cls Lp * cls Lm) ^ n = ((cls L₀) ^ (2 : ℕ)) ^ n := by
    change cls (⟨tensorPow P.obj n, _⟩ : LineBundle Z.left) =
      cls (⟨tensorPow Q.obj n, _⟩ : LineBundle Z.left) at hc
    simpa only [Langlands.AbelianScheme.isoClass_tensorPow, P, Q, LineBundle.isoClass_tensor, pow_two]
      using hc
  refine ⟨n, hn, ?_⟩
  have h := pullback_along_baseChange G v i (cls L) b w a ha v' hv
  have h' : pull w.left (familyClass G v i (cls L)) =
      cls Lp * cls Lm / (cls L₀) ^ (2 : ℕ) := h
  rw [h', div_pow, hc']
  exact div_self' _

end Langlands.GroupScheme.SymmetricTranslationFamily
