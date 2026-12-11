import Langlands.Analysis.SmoothCartesianGerm
import Langlands.Algebra.HahnGeometricWord
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Geometric word polynomials on a Cartesian slice -/

set_option autoImplicit false

noncomputable section

open Filter
open scoped BigOperators ContDiff TensorProduct Topology

namespace Langlands.Analysis.SmoothCartesianGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluate a smooth germ at its base point. -/
def eval (x : E) : SmoothCartesianGerm x →ₐ[ℂ] ℂ where
  toFun g := g.val.liftOn (fun f => f x) fun _ _ h => h.eq_of_nhds
  map_one' := rfl
  map_zero' := rfl
  map_mul' f g := inductionOn f fun _ _ => inductionOn g fun _ _ => rfl
  map_add' f g := inductionOn f fun _ _ => inductionOn g fun _ _ => rfl
  commutes' _ := rfl

@[simp]
theorem eval_ofFunction {x : E} (f : E → ℂ) (hf : ContDiffAt ℝ ∞ f x) :
    eval x (ofFunction f hf) = f x := rfl

/-- Apply a word of complexified constant directional derivatives in order. -/
def complexDirectionalWord (x : E) {J : Type*} (d : J → ℂ ⊗[ℝ] E) (w : List J) :
    Module.End ℂ (SmoothCartesianGerm x) :=
  (w.map fun j => (complexDirectional x (d j)).toLinearMap).prod

variable [FiniteDimensional ℝ E]

local notation "Eℂ" => ℂ ⊗[ℝ] E
local notation "ℓ" => Eℂ →ₗ[ℂ] ℂ

private def realLinearPart (L : ℓ) : E →L[ℝ] ℂ :=
  ((L.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ E 1)).toContinuousLinearMap

private theorem apply_tmul (L : ℓ) (c : ℂ) (v : E) :
    L (c ⊗ₜ[ℝ] v) = c * realLinearPart L v := by
  change L (c ⊗ₜ[ℝ] v) = c • L ((1 : ℂ) ⊗ₜ[ℝ] v)
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private def scaledExp (L : ℓ) (a : ℂ) (y : E) : ℂ :=
  a * Complex.exp (L (1 ⊗ₜ[ℝ] y))

private theorem contDiff_scaledExp (L : ℓ) (a : ℂ) : ContDiff ℝ ∞ (scaledExp L a) :=
  contDiff_const.mul (realLinearPart L).contDiff.cexp

omit [FiniteDimensional ℝ E] in
@[simp]
private theorem scaledExp_zero (L : ℓ) (a : ℂ) : scaledExp L a 0 = a := by
  simp [scaledExp]

private def scaledExpGerm (L : ℓ) (a : ℂ) : SmoothCartesianGerm (0 : E) :=
  ofFunction (scaledExp L a) (contDiff_scaledExp L a).contDiffAt

private theorem complexDirectional_scaledExpGerm (L : ℓ) (a : ℂ) (v : Eℂ) :
    complexDirectional 0 v (scaledExpGerm L a) = L v • scaledExpGerm L a := by
  induction v using TensorProduct.inductionOn with
  | tmul c v =>
    rw [complexDirectional_tmul, Derivation.smul_apply, apply_tmul, ← smul_smul]
    congr 1
    rw [scaledExpGerm, directional_ofFunction]
    apply (ofFunction_eq_iff
      (hg := (contDiff_scaledExp L a).contDiffAt.const_smul (realLinearPart L v))).mpr
    apply Eventually.of_forall
    intro y
    have hd := ((realLinearPart L).hasFDerivAt (x := y)).cexp.const_smul a
    change fderiv ℝ (scaledExp L a) y v = realLinearPart L v * scaledExp L a y
    rw [show fderiv ℝ (scaledExp L a) y =
      a • Complex.exp (realLinearPart L y) • realLinearPart L from hd.fderiv]
    change a * (Complex.exp (realLinearPart L y) * realLinearPart L v) = _
    change _ = realLinearPart L v * (a * Complex.exp (realLinearPart L y))
    ac_rfl
  | add v w hv hw => simp only [map_add, Derivation.add_apply, add_smul, hv, hw]

private theorem contDiffAt_geometricSum (L : ℓ) (a : ℂ) (ha : a ≠ 1) :
    ContDiffAt ℝ ∞ (fun y => (1 - scaledExp L a y)⁻¹) (0 : E) :=
  (contDiffAt_const.sub (contDiff_scaledExp L a).contDiffAt).inv
    (by simpa only [scaledExp_zero] using sub_ne_zero.mpr ha.symm)

private def geometricSumGerm (L : ℓ) (a : ℂ) (ha : a ≠ 1) : SmoothCartesianGerm (0 : E) :=
  ofFunction _ (contDiffAt_geometricSum L a ha)

private theorem one_sub_scaledExpGerm_mul_geometricSumGerm (L : ℓ) (a : ℂ) (ha : a ≠ 1) :
    (1 - scaledExpGerm L a) * geometricSumGerm L a ha = 1 := by
  change ofFunction (fun y => (1 - scaledExp L a y) * (1 - scaledExp L a y)⁻¹)
    ((contDiffAt_const.sub (contDiff_scaledExp L a).contDiffAt).mul
      (contDiffAt_geometricSum L a ha)) = ofFunction (fun _ => 1) contDiffAt_const
  apply ofFunction_eq_iff.mpr
  have h : (fun y => 1 - scaledExp L a y) 0 ≠ 0 := by
    simpa only [scaledExp_zero] using sub_ne_zero.mpr ha.symm
  filter_upwards [(contDiffAt_const.sub (contDiff_scaledExp L a).contDiffAt).continuousAt.eventually
    (eventually_ne_nhds h)] with y hy
  exact mul_inv_cancel₀ hy

variable {I : Type*} [Fintype I]

/-- A scaled exponential divided by a finite product of regular root factors. -/
def geometricExponential (ν : ℓ) (c : I → ℓ) (a : I → ℂ) (κ : ℂ) (y : E) : ℂ :=
  κ * Complex.exp (ν (1 ⊗ₜ[ℝ] y)) * ∏ i, (1 - a i * Complex.exp (c i (1 ⊗ₜ[ℝ] y)))⁻¹

theorem contDiffAt_geometricExponential (ν : ℓ) (c : I → ℓ) (a : I → ℂ)
    (κ : ℂ) (ha : ∀ i, a i ≠ 1) : ContDiffAt ℝ ∞ (geometricExponential ν c a κ) 0 :=
  (contDiff_scaledExp ν κ).contDiffAt.mul
    (contDiffAt_prod fun i _ => contDiffAt_geometricSum (c i) (a i) (ha i))

private theorem geometricExponential_germ (ν : ℓ) (c : I → ℓ) (a : I → ℂ)
    (κ : ℂ) (ha : ∀ i, a i ≠ 1) :
    ofFunction (geometricExponential ν c a κ) (contDiffAt_geometricExponential ν c a κ ha) =
      scaledExpGerm ν κ * ∏ i, geometricSumGerm (c i) (a i) (ha i) := by
  let val : SmoothCartesianGerm (0 : E) →+* Germ (𝓝 (0 : E)) ℂ :=
    { toFun := Subtype.val
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  apply Subtype.ext
  change Germ.coeRingHom (𝓝 (0 : E)) (geometricExponential ν c a κ) =
    val (scaledExpGerm ν κ * ∏ i, geometricSumGerm (c i) (a i) (ha i))
  have he : geometricExponential ν c a κ =
      scaledExp ν κ * ∏ i, fun y => (1 - scaledExp (c i) (a i) y)⁻¹ := by
    funext y
    simp only [geometricExponential, scaledExp, Pi.mul_apply, Finset.prod_apply]
  rw [he]
  simp only [map_mul, map_prod]
  rfl

open Langlands.Algebra MvPolynomial

/-- Iterated constant directional derivatives of a regular geometric exponential
at zero are the complex evaluations of the corresponding word polynomials. -/
theorem eval_complexDirectionalWord_geometricExponential (ν : ℓ) (c : I → ℓ)
    (a : I → ℂ) (κ : ℂ) (ha : ∀ i, a i ≠ 1) {J : Type*} (d : J → Eℂ) (w : List J) :
    eval 0 (complexDirectionalWord 0 d w
      (ofFunction (geometricExponential ν c a κ) (contDiffAt_geometricExponential ν c a κ ha))) =
      κ * aeval (Sum.elim a (fun i => (1 - a i)⁻¹))
        (geometricWord (fun j => ν (d j)) (fun j i => c i (d j)) w) := by
  let q := fun i => scaledExpGerm (c i) (a i)
  let s := fun i => geometricSumGerm (c i) (a i) (ha i)
  let P := geometricWord (fun j => ν (d j)) (fun j i => c i (d j))
  let F := scaledExpGerm ν κ
  have hq (j : J) (i : I) : complexDirectional 0 (d j) (q i) = c i (d j) • q i :=
    complexDirectional_scaledExpGerm (c i) (a i) (d j)
  have hs (j : J) (i : I) :
      complexDirectional 0 (d j) (s i) = c i (d j) • (q i * s i ^ 2) := by
    have hinv : s i * (1 - q i) = 1 := (mul_comm _ _).trans
      (one_sub_scaledExpGerm_mul_geometricSumGerm _ _ (ha i))
    rw [(complexDirectional 0 (d j)).leibniz_of_mul_eq_one hinv, map_sub,
      (complexDirectional 0 (d j)).map_one_eq_zero, zero_sub, hq j i]
    simp only [smul_eq_mul, Algebra.smul_def]
    ring
  have h (w : List J) : complexDirectionalWord 0 d w (F * ∏ i, s i) =
      F * aeval (Sum.elim q s) (P w) := by
    induction w with
    | nil => simp [complexDirectionalWord, P, geometricWord, map_prod]
    | cons j w ih =>
      change complexDirectional 0 (d j) (complexDirectionalWord 0 d w (F * ∏ i, s i)) =
        F * aeval (Sum.elim q s) (ν (d j) • P w +
          geometricWordDerivation (fun i => c i (d j)) (P w))
      rw [ih, Derivation.leibniz, show complexDirectional 0 (d j) F = ν (d j) • F from
        complexDirectional_scaledExpGerm ν κ (d j), map_add, map_smul,
        aeval_geometricWordDerivation q s _ _ (hq j) (hs j)]
      simp only [smul_eq_mul, Algebra.smul_def, mul_add]
      ring
  rw [geometricExponential_germ ν c a κ ha, h, map_mul, MvPolynomial.comp_aeval_apply]
  have hF : eval 0 F = κ := by simp [F, scaledExpGerm]
  rw [hF]
  congr 1
  refine congrArg (fun g => aeval g (P w)) ?_
  funext i
  cases i <;> simp [q, s, scaledExpGerm, geometricSumGerm]

end Langlands.Analysis.SmoothCartesianGerm
