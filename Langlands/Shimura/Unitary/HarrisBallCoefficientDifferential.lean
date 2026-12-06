import Mathlib.Analysis.InnerProductSpace.Calculus
import Langlands.Shimura.Unitary.HarrisBallBoostAdjoint

/-! # Differentiation of Harris boost coefficients -/

noncomputable section

open NormedSpace
open scoped InnerProductSpace Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Algebra.RankOneMatrix

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "G" => HarrisUnitaryGroup (r + 2) I d
local notation "S" => HarrisUnitaryLieModel (r + 2) I d
local notation "L" => HarrisUnitaryLieAlgebra (r + 2) I
local notation "realForm" => harrisUnitaryLieRealForm (r + 2) I d
local notation "Ad" => HarrisUnitaryGroup.adjoint (r + 2) I d
local notation "expG" => harrisUnitaryExp (r + 2) I d
local notation "boost" => harrisBallBoost I d r
local notation "H" => harrisBallSplitGenerator I d r

private theorem harrisUnitaryLieModelAd_parts_of_eigen (g : G) (X : L) (c : ℝ)
    (hX : Ad g X = (c : ℂ) • X) :
    harrisUnitaryLieModelAd g ((realForm).re X) = c • (realForm).re X ∧
      harrisUnitaryLieModelAd g ((realForm).im X) = c • (realForm).im X := by
  let F := realForm
  have hAd (Y : S) : F.incl (harrisUnitaryLieModelAd g Y) = Ad g (F.incl Y) :=
    harrisUnitaryLieModelInclusion_ad g Y
  have hParts :
      F.incl (harrisUnitaryLieModelAd g (F.re X)) +
          Complex.I • F.incl (harrisUnitaryLieModelAd g (F.im X)) =
        F.incl (c • F.re X) + Complex.I • F.incl (c • F.im X) := calc
    _ = Ad g (F.incl (F.re X) + Complex.I • F.incl (F.im X)) := by
      rw [map_add, map_smul, hAd, hAd]
    _ = (c : ℂ) • X := by rw [F.incl_re_add_I_smul_incl_im, hX]
    _ = (c : ℂ) • (F.incl (F.re X) + Complex.I • F.incl (F.im X)) :=
      congrArg ((c : ℂ) • ·) (F.incl_re_add_I_smul_incl_im X).symm
    _ = _ := by
      rw [smul_add, smul_comm (c : ℂ) Complex.I, map_smul, map_smul,
        Complex.coe_smul, Complex.coe_smul]
  exact ⟨by
    simpa only [map_add, F.re_incl, F.re_I_smul_incl, add_zero] using congrArg F.re hParts,
    by simpa only [map_add, F.im_incl, F.im_I_smul_incl, zero_add] using congrArg F.im hParts⟩

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [AddCommGroup V] [Module ℂ V]
  (U : HarrisUnitaryGroup (r + 2) I d →* (E →L[ℂ] E)) (j : V →ₗ[ℂ] E)
  (π : HarrisUnitaryLieAlgebra (r + 2) I →ₗ[ℂ] Module.End ℂ V)
  (hU : ∀ (g : HarrisUnitaryGroup (r + 2) I d) (x y : E),
    inner ℂ (U g x) (U g y) = inner ℂ x y)
  (hd : ∀ (Y : HarrisUnitaryLieModel (r + 2) I d) (x : V),
    HasDerivAt (fun s : ℝ => U (harrisUnitaryExp (r + 2) I d (s • Y)) (j x))
      (j (π ((harrisUnitaryLieRealForm (r + 2) I d).incl Y) x)) 0)

omit [Fintype I] in
private theorem action_mul_apply (g h : G) (x : E) :
    U (g * h) x = U g (U h x) := by
  rw [map_mul]
  rfl

omit [Fintype I] in
include hU in
private theorem inner_action_inv (g : G) (x y : E) :
    inner ℂ (U g x) y = inner ℂ x (U g⁻¹ y) := by
  have h : U g (U g⁻¹ y) = y := by
    rw [← action_mul_apply, mul_inv_cancel, map_one]
    rfl
  simpa only [h] using hU g x (U g⁻¹ y)

/-- The boost coefficient in the convention that is linear in `x`. -/
def harrisBallCoefficient (t : ℝ) (x y : V) : ℂ :=
  inner ℂ (U (boost t) (j y)) (j x)

local notation "coeff" => harrisBallCoefficient U j

include hU hd in
/-- In the coefficient linear in its first vector parameter, the boost derivative acts
by the negative of the split infinitesimal action in that parameter. -/
theorem hasDerivAt_harrisBallCoefficient (t : ℝ) (x y : V) :
    HasDerivAt (fun s => coeff s x y)
      (-coeff t (π ((realForm).incl H) x) y) t := by
  have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hcurve := (hd (-H) x).scomp_of_eq t hshift (sub_self t).symm
  have hinner := ((innerSL ℂ (U (boost t) (j y))).restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivAt t hcurve
  have hfun : (fun s : ℝ => inner ℂ (U (boost t) (j y))
        (U (expG ((s - t) • (-H))) (j x))) = fun s => coeff s x y := by
    funext s
    have hs : boost (s - t) * boost t = boost s := by
      rw [← harrisBallBoost_add, sub_add_cancel]
    have hneg : boost (-(s - t)) = expG ((s - t) • (-H)) := by
      simp only [harrisBallBoost, neg_smul, smul_neg]
    change _ = inner ℂ (U (boost s) (j y)) (j x)
    rw [← hs, action_mul_apply, inner_action_inv U hU (boost (s - t)),
      ← harrisBallBoost_neg, hneg]
  change HasDerivAt (fun s : ℝ => inner ℂ (U (boost t) (j y))
    (U (expG ((s - t) • (-H))) (j x)))
    (inner ℂ (U (boost t) (j y)) ((1 : ℝ) • j (π ((realForm).incl (-H)) x))) t at hinner
  simpa only [hfun, harrisBallCoefficient, one_smul, map_neg, LinearMap.neg_apply,
    inner_neg_right] using hinner

include hU hd in
private theorem harrisUnitaryCoefficient_realLie (g : G) (Y : S) (x y : V) :
    inner ℂ (U g (j y)) (j (π ((realForm).incl Y) x)) =
      -inner ℂ (U g (j (π ((realForm).incl (harrisUnitaryLieModelAd g⁻¹ Y)) y))) (j x) := by
  let Z := harrisUnitaryLieModelAd g⁻¹ Y
  have hcurve (s : ℝ) : expG (s • Y) * g = g * expG (s • Z) := by
    have hz := harrisUnitaryExp_adjoint g⁻¹ (s • Y)
    rw [map_smul] at hz
    change expG (s • Z) = _ at hz
    rw [hz]
    group
  have hy : HasDerivAt (fun s : ℝ => U g (U (expG (s • Z)) (j y)))
      (U g (j (π ((realForm).incl Z) y))) 0 :=
    ((U g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hd Z y)
  have hin := hy.inner ℂ (hd Y x)
  have hfun : (fun s : ℝ => inner ℂ (U g (U (expG (s • Z)) (j y)))
      (U (expG (s • Y)) (j x))) = fun _ => inner ℂ (U g (j y)) (j x) := by
    funext s
    rw [← action_mul_apply, ← hcurve, action_mul_apply, hU]
  rw [hfun] at hin
  have he := hin.unique (hasDerivAt_const (0 : ℝ) (inner ℂ (U g (j y)) (j x)))
  simp only [zero_smul, harrisUnitaryExp_zero, map_one, one_apply_eq_self] at he
  exact eq_neg_of_add_eq_zero_left he

include hU hd in
/-- A real adjoint eigenvalue can be moved through the coefficient by taking the
negative Lie action of the conjugate of the eigenvector on the other vector. -/
theorem harrisUnitaryCoefficient_of_adjoint_eigen (g : G) (X : L) (c : ℝ)
    (hX : Ad g⁻¹ X = (c : ℂ) • X) (x y : V) :
    inner ℂ (U g (j y)) (j (π X x)) =
      -(c : ℂ) * inner ℂ
        (U g (j (π ((realForm).incl ((realForm).re X) -
          Complex.I • (realForm).incl ((realForm).im X)) y))) (j x) := by
  let F := realForm
  obtain ⟨hre, him⟩ := harrisUnitaryLieModelAd_parts_of_eigen g⁻¹ X c hX
  have hr := harrisUnitaryCoefficient_realLie U j π hU hd g (F.re X) x y
  have hi := harrisUnitaryCoefficient_realLie U j π hU hd g (F.im X) x y
  rw [hre] at hr
  rw [him] at hi
  simp only [map_smul, ← Complex.coe_smul, LinearMap.smul_apply, inner_smul_left,
    Complex.conj_ofReal] at hr hi
  nth_rw 1 [← F.incl_re_add_I_smul_incl_im X]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, inner_add_right, inner_sub_left, inner_smul_right,
    inner_smul_left, Complex.conj_I]
  rw [hr, hi]
  ring

include hU hd in
/-- A positive Witt matrix unit acting on the linear vector of a radial coefficient
contributes another coefficient multiplied by an exponentially decaying scalar. -/
theorem harrisBallCoefficient_witt_single (t : ℝ) (i j' : Fin (r + 2)) (z : ℂ) (x y : V) :
    let X := HarrisUnitaryLieAlgebra.mk (harrisWittLie d r (Matrix.single i j' z)).matrices
    coeff t (π X x) y =
      -(Real.exp (-t * ((weight (0 : Fin (r + 2)) (Fin.last (r + 1)) i : ℝ) -
          (weight (0 : Fin (r + 2)) (Fin.last (r + 1)) j' : ℝ))) : ℂ) *
        coeff t x (π ((realForm).incl ((realForm).re X) -
          Complex.I • (realForm).incl ((realForm).im X)) y) := by
  dsimp only
  apply harrisUnitaryCoefficient_of_adjoint_eigen U j π hU hd
  rw [← harrisBallBoost_neg]
  exact harrisBallBoost_adjoint_witt_single (-t) i j' z

end Langlands.Shimura
