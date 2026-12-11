import Langlands.Analysis.ExponentialDifferenceFactor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Projection

/-! # Generalized fixed spaces of split exponential perturbations -/

noncomputable section

open Filter Function NormedSpace Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

local notation "EndE" => E →L[ℝ] E
local notation "D(" A ")" => ContinuousLinearMap.toLinearMap (A - 1 : EndE)
local notation "P(" A ")" => (LinearMap.range D(A))
local notation "Z(" A ")" => (LinearMap.ker D(A))

/-- The transverse component of `A * exp T - 1`, projected along the
fixed space of `A`. It is the restriction when the range is preserved. -/
def exponentialTransverseBlock (A : EndE) (h : IsCompl P(A) Z(A)) (T : EndE) :
    P(A) →L[ℝ] P(A) :=
  let π := (P(A).projectionOnto Z(A) h).toContinuousLinearMap
  π.comp ((A * exp T - 1).comp P(A).subtypeL)

private theorem exponentialTransverseBlock_apply (A : EndE) (h : IsCompl P(A) Z(A))
    (T : EndE) (p : P(A)) (hp : (A * exp T - 1) (p : E) ∈ P(A)) :
    exponentialTransverseBlock A h T p = ⟨(A * exp T - 1) (p : E), hp⟩ :=
  Submodule.projectionOnto_apply_left h ⟨_, hp⟩

/-- Transverse invertibility persists for all sufficiently small perturbations. -/
theorem eventually_isInvertible_exponentialTransverseBlock (A : EndE)
    (h : IsCompl P(A) Z(A)) :
    ∀ᶠ T : EndE in 𝓝 0, (exponentialTransverseBlock A h T).IsInvertible := by
  let B := exponentialTransverseBlock A h
  let π := (P(A).projectionOnto Z(A) h).toContinuousLinearMap
  have hExp : Continuous (exp : EndE → EndE) :=
    continuous_iff_continuousAt.mpr fun T ↦ (exp_analytic (𝕂 := ℝ) T).continuousAt
  have hB : Continuous B := by
    change Continuous (fun T : EndE ↦ π.comp ((A * exp T - 1).comp P(A).subtypeL))
    exact continuous_const.clm_comp
      (((continuous_const.mul hExp).sub continuous_const).clm_comp continuous_const)
  have hinj : Injective (B 0) := by
    apply (LinearMap.ker_eq_bot.mp ?_ :
      Injective (B 0).toLinearMap)
    rw [LinearMap.ker_eq_bot']
    intro p hp
    have hDp : (A * exp (0 : EndE) - 1) (p : E) ∈ P(A) := by
      rw [exp_zero, mul_one]
      exact LinearMap.mem_range_self D(A) (p : E)
    have hpZ : (p : E) ∈ Z(A) := by
      apply LinearMap.mem_ker.mpr
      have hBz : B 0 p = 0 := hp
      rw [exponentialTransverseBlock_apply A h 0 p hDp] at hBz
      have hzero : (A * exp (0 : EndE) - 1) (p : E) = 0 :=
        congrArg (fun w : P(A) ↦ (w : E)) hBz
      rw [exp_zero, mul_one] at hzero
      exact hzero
    exact Subtype.ext (Submodule.disjoint_def.mp h.disjoint _ p.property hpZ)
  have hB₀ : (B 0).IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo (B 0).toLinearMap hinj).toContinuousLinearEquiv, rfl⟩
  exact hB.continuousAt.eventually (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hB₀)

omit [FiniteDimensional ℝ E] in
private theorem mapsTo_range_ker_of_commute {D F : Module.End ℝ E} (h : Commute D F) :
    MapsTo F D.range D.range ∧ MapsTo F D.ker D.ker := by
  constructor
  · rintro _ ⟨x, rfl⟩
    exact ⟨F x, LinearMap.congr_fun h.eq x⟩
  · intro x hx
    have hDx : D x = 0 := hx
    change D (F x) = 0
    have hDF : D (F x) = F (D x) := LinearMap.congr_fun h.eq x
    rw [hDF, hDx, map_zero]

omit [FiniteDimensional ℝ E] in
private theorem mapsTo_end_pow {F : Module.End ℝ E} {W : Submodule ℝ E}
    (h : MapsTo F W W) (n : ℕ) : MapsTo (F ^ n) W W := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero]
    exact hx
  | succ n ih =>
    intro x hx
    rw [pow_succ', Module.End.mul_apply]
    exact h (ih hx)

omit [FiniteDimensional ℝ E] in
private theorem mem_of_pow_eq_zero_of_complement
    {F : Module.End ℝ E} {P Q : Submodule ℝ E} (hPQ : IsCompl P Q)
    (hP : MapsTo F P P) (hQ : MapsTo F Q Q) (hinj : ∀ x ∈ P, F x = 0 → x = 0)
    {v : E} {n : ℕ} (hv : (F ^ n) v = 0) : v ∈ Q := by
  have hmem : v ∈ P ⊔ Q := hPQ.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hmem
  have heq : (F ^ n) p = -((F ^ n) q) := eq_neg_of_add_eq_zero_left
    (by simpa only [map_add] using hv)
  have hpQ : (F ^ n) p ∈ Q := heq.symm ▸ Q.neg_mem (mapsTo_end_pow hQ n hq)
  have hp0 : (F ^ n) p = 0 :=
    Submodule.disjoint_def.mp hPQ.disjoint _ (mapsTo_end_pow hP n hp) hpQ
  have hinjPow (m : ℕ) (hm : (F ^ m) p = 0) : p = 0 := by
    induction m with
    | zero => simpa using hm
    | succ m ih => exact ih (hinj _ (mapsTo_end_pow hP m hp)
        (by simpa only [pow_succ', Module.End.mul_apply] using hm))
  rwa [hinjPow n hp0, zero_add]

/-- A sufficiently small commuting exponential perturbation contributes
generalized fixed vectors only on the fixed space of the original split operator. -/
theorem eventually_maxGenEigenspace_mul_exp_one_eq (A : EndE)
    (h : IsCompl P(A) Z(A)) :
    ∀ᶠ T : EndE in 𝓝 0, Commute A T →
      Module.End.maxGenEigenspace (A * exp T).toLinearMap 1 =
        Z(A) ⊓ Module.End.maxGenEigenspace T.toLinearMap 0 := by
  filter_upwards [eventually_isInvertible_exponentialTransverseBlock A h,
    eventually_maxGenEigenspace_exp_one_eq (E := E)] with T hInv hExp hAT
  let F := (A * exp T - 1).toLinearMap
  let B := (exp T - 1 : EndE).toLinearMap
  have hAExp : Commute A (exp T) := hAT.exp_right
  have hAF : Commute A (A * exp T - 1) :=
    ((Commute.refl A).mul_right hAExp).sub_right (Commute.one_right A)
  have hDF : Commute D(A) F :=
    (hAF.sub_left (Commute.one_left _)).map ContinuousLinearMap.toLinearMapRingHom
  have hDE : Commute D(A) (exp T).toLinearMap :=
    (hAExp.sub_left (Commute.one_left _)).map ContinuousLinearMap.toLinearMapRingHom
  have hP := (mapsTo_range_ker_of_commute hDF).1
  have hQ := (mapsTo_range_ker_of_commute hDF).2
  have hBQ : MapsTo B Z(A) Z(A) := fun x hx ↦
    Z(A).sub_mem ((mapsTo_range_ker_of_commute hDE).2 hx) hx
  have hF (x : E) (hx : x ∈ Z(A)) : F x = B x := by
    have hz : exp T x ∈ Z(A) := (mapsTo_range_ker_of_commute hDE).2 hx
    have hzfix : A (exp T x) = exp T x := sub_eq_zero.mp (LinearMap.mem_ker.mp hz)
    change A (exp T x) - x = exp T x - x
    rw [hzfix]
  have hpow (n : ℕ) (x : E) (hx : x ∈ Z(A)) : (F ^ n) x = (B ^ n) x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, hF x hx]
      exact ih _ (hBQ hx)
  have hinj (x : E) (hx : x ∈ P(A)) (hFx : F x = 0) : x = 0 := by
    let p : P(A) := ⟨x, hx⟩
    have hp : exponentialTransverseBlock A h T p = 0 := by
      rw [exponentialTransverseBlock_apply A h T p (hP hx)]
      exact Subtype.ext hFx
    obtain ⟨e, he⟩ := hInv
    have hpe : e p = 0 := by
      change (e : P(A) →L[ℝ] P(A)) p = 0
      rw [he]
      exact hp
    have hp0 : p = 0 := e.injective (hpe.trans e.map_zero.symm)
    exact congrArg Subtype.val hp0
  rw [← hExp, Module.End.maxGenEigenspace_eq_maxGenEigenspace_zero (A * exp T).toLinearMap 1,
    Module.End.maxGenEigenspace_eq_maxGenEigenspace_zero (exp T).toLinearMap 1]
  simp only [one_smul]
  change Module.End.maxGenEigenspace F 0 = Z(A) ⊓ Module.End.maxGenEigenspace B 0
  ext x
  simp only [Submodule.mem_inf, Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
  constructor
  · rintro ⟨n, hn⟩
    have hx := mem_of_pow_eq_zero_of_complement h hP hQ hinj hn
    exact ⟨hx, n, (hpow n x hx).symm.trans hn⟩
  · rintro ⟨hx, n, hn⟩
    exact ⟨n, (hpow n x hx).trans hn⟩

end Langlands.Analysis
