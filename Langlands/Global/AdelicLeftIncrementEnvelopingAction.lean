import Langlands.Geometry.Manifold.ProductGroupDirectional
import Langlands.Global.AdelicNormOneEnvelopingAdjoint
import Langlands.Global.AdelicLeviCenterTransferReduction
import Langlands.Automorphic.GroupSchemeAutomorphicLeftTranslation

/-! # Enveloping differentiation through left archimedean increments

For a morphism `j : H ⟶ G` of smooth affine group schemes over a number field, an element `a`
of the enveloping algebra of `H(F_∞)` acts on plot-smooth functions on `G(F_∞)` by
`x ↦ (a · [m ↦ f(j(m) x)])(1)` (`plotSmoothLeftIncrementAction`). This operator commutes
with right translations and with every right enveloping differential of `G(F_∞)`, and at
`x` it is the right derivative by `Ad(x⁻¹) j_*(a)`. -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open scoped CategoryTheory.MonObj ContDiff Manifold Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global InfiniteAdelicGroupPoints GroupScheme Langlands.Geometry.Manifold

variable {F : Type} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine H.X.left]
  {d e : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hsmoothH : SmoothOfRelativeDimension e H.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (hcalcH : AdelicDifferentialCommutator F H hsmoothH) (j : H ⟶ G)

local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "H∞" => InfiniteAdelicGroupPoints F H
local notation "IG" => 𝓘(ℝ, smoothModel F d)
local notation "IH" => 𝓘(ℝ, smoothModel F e)
local notation "IP" => (IH).prod (IG)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "SG" => InfinitePlotSmoothFunctions F G
local notation "UG" => AdelicEnvelopingAlgebra F G hsmooth
local notation "UH" => AdelicEnvelopingAlgebra F H hsmoothH
local notation "DG" => plotSmoothEnvelopingAction F G hsmooth hcalc
local notation "DH" => plotSmoothEnvelopingAction F H hsmoothH hcalcH
local notation "j∞" => H.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F))
local notation "sectionAt[" x "]" => (plotSmoothPullback j).comp (plotSmoothRightTranslation x)

/-- A word of real enveloping generators acts as the corresponding
composition of invariant directional derivatives. -/
theorem plotSmoothEnvelopingAction_word_eval (w : List (smoothModel F d)) (f : SG) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    (DG (adelicDirectionalWordEnveloping hsmooth w) f).val =
      List.foldr (groupDirectionalValue IG) f.val w := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup IG (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  induction w with
  | nil =>
    change (DG 1 f).val = f.val
    rw [map_one, Module.End.one_apply]
  | cons X w ih =>
    let X' : UG := UniversalEnvelopingAlgebra.ι ℂ
      ((1 : ℂ) ⊗ₜ[ℝ] (X : GroupLieAlgebra IG G∞))
    change (DG (X' * adelicDirectionalWordEnveloping hsmooth w) f).val = _
    rw [map_mul, Module.End.mul_apply, plotSmoothEnvelopingAction_real_generator, List.foldr_cons]
    exact congrArg (groupDirectionalValue IG X) ih

set_option maxHeartbeats 3200000 in
include hsmooth in
private theorem leftIncrement_word_smooth (w : List (smoothModel F e)) (f : SG) :
    (fun x : G∞ => (DH (adelicDirectionalWordEnveloping hsmoothH w) (sectionAt[x] f)).val 1) ∈ SG := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothChartedSpace F H hsmoothH
  let := smoothLieGroup F G hsmooth
  let := smoothLieGroup F H hsmoothH
  let u (p : H∞ × G∞) := f.val (j∞ p.1 * p.2)
  have hu : ContMDiff IP IC ∞ u :=
    ((isPlotSmooth_iff_contMDiff F G hsmooth _).mp f.property).comp
      (((contMDiff_affinePointsTarget F hsmoothH hsmooth j).comp contMDiff_fst).mul contMDiff_snd)
  have hc := contMDiff_foldr_groupDirectionalValue_prod_fst w hu
  have ht := hc.comp (contMDiff_const.prodMk contMDiff_id :
    ContMDiff IG IP ∞ (fun x : G∞ => ((1 : H∞), x)))
  have hsm : ContMDiff IG IC ∞
      (fun x : G∞ => (DH (adelicDirectionalWordEnveloping hsmoothH w) (sectionAt[x] f)).val 1) := by
    convert ht using 1
    funext x
    exact (congrFun (plotSmoothEnvelopingAction_word_eval hsmoothH hcalcH w (sectionAt[x] f)) 1).trans
      (foldr_groupDirectionalValue_prod_fst w hu 1 x).symm
  exact (isPlotSmooth_iff_contMDiff F G hsmooth _).mpr hsm

set_option maxHeartbeats 3200000 in
include hsmooth in
private theorem leftIncrement_smooth (a : UH) (f : SG) :
    (fun x : G∞ => (DH a (sectionAt[x] f)).val 1) ∈ SG := by
  obtain ⟨c, hc⟩ := exists_adelicDirectionalWordExpansion hsmoothH a
  let L (w : List (smoothModel F e)) : SG :=
    ⟨_, leftIncrement_word_smooth hsmooth hsmoothH hcalcH j w f⟩
  let P (x : G∞) : UH →ₗ[ℂ] ℂ :=
    (LinearMap.proj 1).comp ((InfinitePlotSmoothFunctions F H).subtype.comp
      ((LinearMap.applyₗ (sectionAt[x] f)).comp (DH).toLinearMap))
  have he : (fun x : G∞ => (DH a (sectionAt[x] f)).val 1) =
      (c.sum fun w r => r • L w).val := by
    funext x
    change P x a = ((c.sum fun w r => r • L w).val) x
    rw [← hc]
    simp only [Finsupp.sum, map_sum, map_smul, Submodule.coe_sum, Finset.sum_apply,
      Submodule.coe_smul, Pi.smul_apply, P, L]
    rfl
  exact he.symm ▸ (c.sum fun w r => r • L w).property

/-- Evaluate the actual enveloping derivative of the left-increment
section at the identity, as a smooth function of the base point. -/
def plotSmoothLeftIncrementAction : UH →ₗ[ℂ] Module.End ℂ SG where
  toFun a :=
    { toFun := fun f => ⟨_, leftIncrement_smooth hsmooth hsmoothH hcalcH j a f⟩
      map_add' f g := by
        apply Subtype.ext
        funext x
        simp only [map_add, Submodule.coe_add, Pi.add_apply]
      map_smul' r f := by
        apply Subtype.ext
        funext x
        change (DH a (sectionAt[x] (r • f))).val 1 = r • (DH a (sectionAt[x] f)).val 1
        rw [map_smul, map_smul]
        rfl }
  map_add' a b := by
    ext f x
    change (DH (a + b) (sectionAt[x] f)).val 1 =
      (DH a (sectionAt[x] f)).val 1 + (DH b (sectionAt[x] f)).val 1
    rw [map_add]
    rfl
  map_smul' r a := by
    ext f x
    change (DH (r • a) (sectionAt[x] f)).val 1 = r • (DH a (sectionAt[x] f)).val 1
    rw [map_smul]
    rfl

local notation "L" => plotSmoothLeftIncrementAction hsmooth hsmoothH hcalcH j

@[simp]
theorem plotSmoothLeftIncrementAction_apply (a : UH) (f : SG) (x : G∞) :
    (L a f).val x = (DH a (sectionAt[x] f)).val 1 := rfl

/-- Left-increment evaluation commutes with positive right translation. -/
theorem plotSmoothLeftIncrementAction_rightTranslation (a : UH) (f : SG) (k : G∞) :
    L a (plotSmoothRightTranslation k f) = plotSmoothRightTranslation k (L a f) := by
  apply Subtype.ext
  funext x
  change (DH a (sectionAt[x] (plotSmoothRightTranslation k f))).val 1 =
    (DH a (sectionAt[x * k] f)).val 1
  apply congrArg (fun u : InfinitePlotSmoothFunctions F H => (DH a u).val 1)
  apply Subtype.ext
  funext m
  exact congrArg f.val (mul_assoc (j∞ m) x k)

set_option maxHeartbeats 3500000 in
/-- Express the left-increment value as a right derivative with the
pushforward enveloping element conjugated by the base point. -/
theorem plotSmoothLeftIncrementAction_eq_rightEnveloping (a : UH) (f : SG) (x : G∞) :
    (L a f).val x =
      (DG (adelicEnvelopingConjugation F G hsmooth x⁻¹ (pointEnvelopingMap F hsmoothH hsmooth j a)) f).val x := by
  let b := pointEnvelopingMap F hsmoothH hsmooth j a
  have hp := congrArg (fun q : SG →ₗ[ℂ] InfinitePlotSmoothFunctions F H =>
    (q (plotSmoothRightTranslation x f)).val 1)
    (plotSmoothPullback_envelopingAction hsmoothH hsmooth hcalcH hcalc j a)
  have hk := plotSmoothRightTranslation_envelopingAction hsmooth hcalc x
    (adelicEnvelopingConjugation F G hsmooth x⁻¹ b)
  rw [adelicEnvelopingConjugation_apply_inv F G hsmooth] at hk
  have hv := congrArg (fun q : SG →ₗ[ℂ] SG => (q f).val 1) hk
  change (DG (adelicEnvelopingConjugation F G hsmooth x⁻¹ b) f).val (1 * x) =
    (DG b (plotSmoothRightTranslation x f)).val 1 at hv
  rw [one_mul] at hv
  calc
    _ = (plotSmoothPullback j (DG b (plotSmoothRightTranslation x f))).val 1 := hp.symm
    _ = (DG b (plotSmoothRightTranslation x f)).val 1 := by rw [plotSmoothPullback_apply, map_one]
    _ = _ := hv.symm

set_option maxHeartbeats 4600000 in
private theorem leftIncrement_word_commute
    (u : List (smoothModel F e)) (v : List (smoothModel F d)) :
    Commute (L (adelicDirectionalWordEnveloping hsmoothH u)) (DG (adelicDirectionalWordEnveloping hsmooth v)) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothChartedSpace F H hsmoothH
  let := smoothLieGroup F G hsmooth
  let := smoothLieGroup F H hsmoothH
  let D₁ (p : H∞ × G∞ → ℂ) := List.foldr (fun X h => groupDirectionalValue IP (X, 0) h) p u
  let D₂ (p : H∞ × G∞ → ℂ) := List.foldr (fun Y h => groupDirectionalValue IP (0, Y) h) p v
  let a := adelicDirectionalWordEnveloping hsmoothH u
  let b := adelicDirectionalWordEnveloping hsmooth v
  change L a * DG b = DG b * L a
  ext f x
  change (L a (DG b f)).val x = (DG b (L a f)).val x
  let p (y : H∞ × G∞) := f.val (j∞ y.1 * y.2)
  have hp : ContMDiff IP IC ∞ p :=
    ((isPlotSmooth_iff_contMDiff F G hsmooth _).mp f.property).comp
      (((contMDiff_affinePointsTarget F hsmoothH hsmooth j).comp contMDiff_fst).mul contMDiff_snd)
  have hp₁ : ContMDiff IP IC ∞ (D₁ p) :=
    contMDiff_foldr_groupDirectionalValue_prod_fst u hp
  have hp₂ : ContMDiff IP IC ∞ (D₂ p) :=
    contMDiff_foldr_groupDirectionalValue_prod_snd v hp
  have h₁ (y : G∞) : (L a f).val y = D₁ p (1, y) := by
    rw [plotSmoothLeftIncrementAction_apply]
    exact (congrFun (plotSmoothEnvelopingAction_word_eval hsmoothH hcalcH u (sectionAt[y] f)) 1).trans
      (foldr_groupDirectionalValue_prod_fst u hp 1 y).symm
  have h₂ (m : H∞) (y : G∞) : D₂ p (m, y) = (DG b f).val (j∞ m * y) := by
    refine (foldr_groupDirectionalValue_prod_snd v hp m y).trans ?_
    have h := congrFun (plotSmoothEnvelopingAction_word_eval hsmooth hcalc v
      (plotSmoothLeftTranslation F G (j∞ m) f)) y
    rw [plotSmoothEnvelopingAction_leftTranslation hcalc, plotSmoothLeftTranslation_apply] at h
    exact h.symm
  have hLf : (L a (DG b f)).val x = D₁ (D₂ p) (1, x) := by
    rw [plotSmoothLeftIncrementAction_apply]
    have hfun : (sectionAt[x] (DG b f)).val = fun m => D₂ p (m, x) :=
      funext fun m => (h₂ m x).symm
    calc (DH a (sectionAt[x] (DG b f))).val 1
        = List.foldr (groupDirectionalValue IH) (sectionAt[x] (DG b f)).val u 1 :=
          congrFun (plotSmoothEnvelopingAction_word_eval hsmoothH hcalcH u (sectionAt[x] (DG b f))) 1
      _ = List.foldr (groupDirectionalValue IH) (fun m => D₂ p (m, x)) u 1 :=
          congrArg (fun φ => List.foldr (groupDirectionalValue IH) φ u 1) hfun
      _ = D₁ (D₂ p) (1, x) := (foldr_groupDirectionalValue_prod_fst u hp₂ 1 x).symm
  have hRf : (DG b (L a f)).val x = D₂ (D₁ p) (1, x) := by
    calc (DG b (L a f)).val x
        = List.foldr (groupDirectionalValue IG) (L a f).val v x :=
          congrFun (plotSmoothEnvelopingAction_word_eval hsmooth hcalc v (L a f)) x
      _ = List.foldr (groupDirectionalValue IG) (fun y => D₁ p (1, y)) v x :=
          congrArg (fun φ => List.foldr (groupDirectionalValue IG) φ v x) (funext h₁)
      _ = D₂ (D₁ p) (1, x) := (foldr_groupDirectionalValue_prod_snd v hp₁ 1 x).symm
  rw [hLf, hRf]
  exact congrFun (foldr_groupDirectionalValue_prod_commute u v hp) (1, x)

set_option maxHeartbeats 3400000 in
/-- The left-increment operation commutes with every ambient right
enveloping differential. -/
theorem plotSmoothLeftIncrementAction_commute (a : UH) (b : UG) : Commute (L a) (DG b) := by
  have ha : a ∈ Submodule.span ℂ (Set.range (adelicDirectionalWordEnveloping hsmoothH)) := by
    rw [span_adelicDirectionalWordEnveloping]
    exact Submodule.mem_top
  have hb : b ∈ Submodule.span ℂ (Set.range (adelicDirectionalWordEnveloping hsmooth)) := by
    rw [span_adelicDirectionalWordEnveloping]
    exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨v, rfl⟩ := hb
      exact leftIncrement_word_commute hsmooth hsmoothH hcalc hcalcH j u v
    | zero => rw [map_zero]; exact Commute.zero_right _
    | add b₁ b₂ _ _ h₁ h₂ =>
      rw [map_add]
      exact h₁.add_right h₂
    | smul r b _ h =>
      rw [map_smul]
      exact h.smul_right r
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add a₁ a₂ _ _ h₁ h₂ =>
    rw [map_add]
    exact h₁.add_left h₂
  | smul r a _ h =>
    rw [map_smul]
    exact h.smul_left r

end Langlands.Automorphic.GroupSchemeFunctions
