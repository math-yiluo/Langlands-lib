import Langlands.Analysis.PolynomialExponentialLimitLoose

/-! # Integration of parameter-dependent polynomial exponentials

A pointwise integrable family with exponents in one finite set and bounded
degrees has a polynomial-exponential integral. A parameter-dependent
translation of the polynomial-exponential variable preserves those bounds.
-/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.Analysis

open Langlands.Global (finiteDimensional_polynomialFunctions polynomialFunctions)

theorem IsPolyExpWithin.translate {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Set (V →ₗ[ℝ] ℂ)} {d : ℕ} {f : V → ℂ}
    (hf : IsPolyExpWithin S d f) (b : V) :
    IsPolyExpWithin S d (fun x => f (x + b)) := by
  obtain ⟨m, lam, deg, P, hlam, hP, hdeg, he⟩ := hf
  refine ⟨m, lam, deg, fun k x => Complex.exp (lam k b) * P k (x + b),
    hlam, fun k => ?_, hdeg, fun x => ?_⟩
  · exact Submodule.smul_mem _ _ (PolyExpLimit.pol_translate (hP k) b)
  · change f (x + b) = _
    rw [he (x + b)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_add, Complex.exp_add]
    ring

/-- Integrating a family with a common finite exponent set and a common
`IsPolyExpWithin` bound preserves the exponent set, even after a translation
in the argument depending on the integration variable. -/
def PolynomialExponentialParameterIntegralStatement : Prop :=
  ∀ {V Ω : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace Ω] (S : Finset (V →ₗ[ℝ] ℂ)) (d : ℕ)
    (μ : Measure Ω) (f : Ω → V → ℂ) (b : Ω → V),
    (∀ y, IsPolyExpWithin (↑S : Set (V →ₗ[ℝ] ℂ)) d (f y)) →
    (∀ x, Integrable (fun y => f y (x + b y)) μ) →
    IsPolyExpWithin (↑S : Set (V →ₗ[ℝ] ℂ)) (S.card * (d + 1))
      (fun x => ∫ y, f y (x + b y) ∂μ)

theorem polynomialExponentialParameterIntegral : PolynomialExponentialParameterIntegralStatement := by
  classical
  intro V Ω _ _ _ _ S d μ f b hf hi
  let modulate (a : S) : (V → ℂ) →ₗ[ℂ] (V → ℂ) :=
    LinearMap.mulLeft ℂ (fun x => Complex.exp (a.val x))
  let W (a : S) := (polynomialFunctions V d).map (modulate a)
  let U := ⨆ a, W a
  let : FiniteDimensional ℂ (polynomialFunctions V d) := finiteDimensional_polynomialFunctions d
  let (a : S) : FiniteDimensional ℂ (W a) :=
    inferInstanceAs (FiniteDimensional ℂ ((polynomialFunctions V d).map (modulate a)))
  let : FiniteDimensional ℂ U := Submodule.finiteDimensional_iSup W
  have hmem {g : V → ℂ} (hg : IsPolyExpWithin (↑S : Set (V →ₗ[ℝ] ℂ)) d g) : g ∈ U := by
    obtain ⟨m, lam, deg, P, hS, hP, hdeg, he⟩ := hg
    have hsum : g = ∑ i : Fin m, modulate ⟨lam i, hS i⟩ (P i) := by
      funext x
      rw [he x, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsum]
    refine U.sum_mem fun i hi => (le_iSup W ⟨lam i, hS i⟩) ?_
    have hdi := (Finset.single_le_sum (f := fun j => deg j + 1)
      (fun j _ => Nat.zero_le _) hi).trans hdeg
    exact Submodule.mem_map_of_mem ((PolyExpLimit.pol_mono (by omega)) (hP i))
  have hint := Langlands.Archimedean.InductionStages.integral_mem μ U
    (w := fun y x => f y (x + b y)) (fun y => hmem ((hf y).translate (b y))) hi
  obtain ⟨q, hq, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp W _).mp hint
  choose P hP he using fun a => Submodule.mem_map.mp (hq a)
  let e := S.equivFin.symm
  refine ⟨S.card, fun i => (e i).val, fun _ => d, fun i => P (e i),
    fun i => (e i).property, fun i => hP (e i), by simp, fun x => ?_⟩
  rw [Finsupp.sum_fintype q (fun _ z => z) (fun _ => rfl)] at hsum
  calc
    (∫ y, f y (x + b y) ∂μ) = ∑ a : S, q a x :=
      (congrFun hsum x).symm.trans (Finset.sum_apply ..)
    _ = ∑ a : S, P a x * Complex.exp (a.val x) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← he a]
      exact mul_comm _ _
    _ = ∑ i, P (e i) x * Complex.exp ((e i).val x) :=
      (Equiv.sum_comp e (fun a : S => P a x * Complex.exp (a.val x))).symm

end Langlands.Analysis
