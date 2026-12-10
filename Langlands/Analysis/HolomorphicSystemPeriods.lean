import Langlands.Analysis.HolomorphicSystemSolutions
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Period translations of a holomorphic first-order system -/

noncomputable section

open Set

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι : Type*}

section Translation

variable {E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Precomposition by a translation that preserves the domain and the coefficients. -/
def systemSolutionTranslate
    {A : ι → (ι → ℂ) → E →L[ℂ] E} {U : Set (ι → ℂ)} (v : ι → ℂ)
    (hU : MapsTo (fun z => z + v) U U)
    (hA : ∀ i, EqOn (fun z => A i (z + v)) (A i) U) :
    Module.End ℂ (restrictedHolomorphicSystemSolutions A U) :=
  let shift : U → U := fun z => ⟨z.val + v, hU z.property⟩
  let translate := (LinearMap.funLeft ℂ E shift).comp
    (restrictedHolomorphicSystemSolutions A U).subtype
  LinearMap.codRestrict _ translate (by
    intro f
    obtain ⟨F, hF, hf⟩ := f.property
    refine ⟨fun z => F (z + v), ?_, ?_⟩
    · intro z hz
      have h := (hF (z + v) (hU hz)).comp z ((hasFDerivAt_id z).add_const v)
      have hderiv : systemDerivative A (z + v) (F (z + v)) =
          systemDerivative A z (F (z + v)) := by
        ext w
        simp only [systemDerivative_apply]
        exact Finset.sum_congr rfl fun i _ =>
          congrArg (fun T : E →L[ℂ] E => w i • T (F (z + v))) (hA i hz)
      change HasFDerivAt (fun z' : ι → ℂ => F (z' + v)) (systemDerivative A z (F (z + v))) z
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq, hderiv] using h
    · change _ = (LinearMap.funLeft ℂ E shift) (f : U → E)
      rw [← hf]
      rfl)

@[simp]
theorem systemSolutionTranslate_apply
    {A : ι → (ι → ℂ) → E →L[ℂ] E} {U : Set (ι → ℂ)}
    (v : ι → ℂ) (hU : MapsTo (fun z => z + v) U U)
    (hA : ∀ i, EqOn (fun z => A i (z + v)) (A i) U)
    (f : restrictedHolomorphicSystemSolutions A U) (z : U) :
    (systemSolutionTranslate v hU hA f : U → E) z = (f : U → E) ⟨z.val + v, hU z.property⟩ :=
  rfl

end Translation

/-- The product of left half-planes with the indicated real bounds. -/
def logarithmicDomain (r : ι → ℝ) : Set (ι → ℂ) :=
  {w | ∀ i, (w i).re < r i}

theorem convex_logarithmicDomain (r : ι → ℝ) : Convex ℝ (logarithmicDomain r) := by
  simpa [logarithmicDomain, Set.pi] using
    (convex_pi (s := (univ : Set ι)) (t := fun i => {z : ℂ | z.re < r i})
      fun i _ => convex_halfSpace_re_lt (r i))

/-- The product of punctured discs of radii `exp (r i)`. -/
def puncturedPolydisc (r : ι → ℝ) : Set (ι → ℂ) :=
  {z | ∀ i, z i ≠ 0 ∧ ‖z i‖ < Real.exp (r i)}

/-- Coordinatewise complex exponentiation. -/
def coordinateExp (w : ι → ℂ) : ι → ℂ :=
  fun i => Complex.exp (w i)

theorem continuous_coordinateExp : Continuous (coordinateExp : (ι → ℂ) → (ι → ℂ)) :=
  continuous_pi fun i => Complex.continuous_exp.comp (continuous_apply i)

theorem mapsTo_coordinateExp (r : ι → ℝ) :
    MapsTo coordinateExp (logarithmicDomain r) (puncturedPolydisc r) := by
  intro w hw i
  exact ⟨Complex.exp_ne_zero _, by
    rw [coordinateExp, Complex.norm_exp]
    exact Real.exp_lt_exp.mpr (hw i)⟩

theorem surjOn_coordinateExp (r : ι → ℝ) :
    SurjOn coordinateExp (logarithmicDomain r) (puncturedPolydisc r) := by
  intro z hz
  refine ⟨fun i => Complex.log (z i), fun i => ?_, funext fun i => ?_⟩
  · rw [Complex.log_re]
    exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr (hz i).1)).mpr (hz i).2
  · exact Complex.exp_log (hz i).1

/-- A period of coordinatewise complex exponentiation. -/
def logarithmicPeriod (n : ι → ℤ) : ι → ℂ :=
  fun i => (n i : ℂ) * (2 * Real.pi * Complex.I)

@[simp] theorem logarithmicPeriod_zero : logarithmicPeriod (0 : ι → ℤ) = 0 := by
  ext i
  simp [logarithmicPeriod]

theorem logarithmicPeriod_add (m n : ι → ℤ) :
    logarithmicPeriod (m + n) = logarithmicPeriod m + logarithmicPeriod n := by
  ext i
  simp [logarithmicPeriod, add_mul]

theorem coordinateExp_add_period (w : ι → ℂ) (n : ι → ℤ) :
    coordinateExp (w + logarithmicPeriod n) = coordinateExp w := by
  funext i
  simp [coordinateExp, logarithmicPeriod, Complex.exp_add]

theorem coordinateExp_eq_coordinateExp_iff (w v : ι → ℂ) :
    coordinateExp w = coordinateExp v ↔ ∃ n : ι → ℤ, w = v + logarithmicPeriod n := by
  constructor
  · intro h
    choose n hn using fun i => Complex.exp_eq_exp_iff_exists_int.mp (congrFun h i)
    exact ⟨n, funext hn⟩
  · rintro ⟨n, rfl⟩
    exact coordinateExp_add_period v n

theorem mapsTo_logarithmicPeriod (r : ι → ℝ) (n : ι → ℤ) :
    MapsTo (fun w => w + logarithmicPeriod n) (logarithmicDomain r) (logarithmicDomain r) := by
  intro w hw i
  simpa [logarithmicPeriod, Complex.add_re, Complex.mul_re, Complex.mul_im] using hw i

section Action

variable {E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Translation on the logarithmic solutions for a system with coefficients pulled back
by coordinatewise exponentiation. -/
def logarithmicSolutionPeriod
    (A : ι → (ι → ℂ) → E →L[ℂ] E) (r : ι → ℝ) (n : ι → ℤ) :
    Module.End ℂ (restrictedHolomorphicSystemSolutions
      (fun i w => A i (coordinateExp w)) (logarithmicDomain r)) :=
  systemSolutionTranslate (logarithmicPeriod n) (mapsTo_logarithmicPeriod r n)
    (fun i w _ => congrArg (A i) (coordinateExp_add_period w n))

@[simp]
theorem logarithmicSolutionPeriod_zero (A : ι → (ι → ℂ) → E →L[ℂ] E) (r : ι → ℝ) :
    logarithmicSolutionPeriod A r 0 = 1 := by
  ext f z
  change (f : logarithmicDomain r → E) ⟨z.val + logarithmicPeriod 0,
    mapsTo_logarithmicPeriod r 0 z.property⟩ = (f : logarithmicDomain r → E) z
  apply congrArg (f : logarithmicDomain r → E)
  apply Subtype.ext
  change z.val + logarithmicPeriod 0 = z.val
  simp

theorem logarithmicSolutionPeriod_add (A : ι → (ι → ℂ) → E →L[ℂ] E) (r : ι → ℝ)
    (m n : ι → ℤ) :
    logarithmicSolutionPeriod A r (m + n) =
      logarithmicSolutionPeriod A r m * logarithmicSolutionPeriod A r n := by
  ext f z
  change (f : logarithmicDomain r → E) ⟨z.val + logarithmicPeriod (m + n), _⟩ =
    (f : logarithmicDomain r → E) ⟨(z.val + logarithmicPeriod m) + logarithmicPeriod n, _⟩
  apply congrArg (f : logarithmicDomain r → E)
  apply Subtype.ext
  change z.val + logarithmicPeriod (m + n) = (z.val + logarithmicPeriod m) + logarithmicPeriod n
  rw [logarithmicPeriod_add, add_assoc]

/-- Precomposition by the opposite period is the inverse translation. -/
def logarithmicSolutionPeriodEquiv
    (A : ι → (ι → ℂ) → E →L[ℂ] E) (r : ι → ℝ) (n : ι → ℤ) :
    restrictedHolomorphicSystemSolutions (fun i w => A i (coordinateExp w)) (logarithmicDomain r)
      ≃ₗ[ℂ] restrictedHolomorphicSystemSolutions
        (fun i w => A i (coordinateExp w)) (logarithmicDomain r) :=
  LinearEquiv.ofLinearMap (logarithmicSolutionPeriod A r n) (logarithmicSolutionPeriod A r (-n))
    (by change logarithmicSolutionPeriod A r n * logarithmicSolutionPeriod A r (-n) = 1
        rw [← logarithmicSolutionPeriod_add, add_neg_cancel, logarithmicSolutionPeriod_zero])
    (by change logarithmicSolutionPeriod A r (-n) * logarithmicSolutionPeriod A r n = 1
        rw [← logarithmicSolutionPeriod_add, neg_add_cancel, logarithmicSolutionPeriod_zero])

theorem logarithmicSolutionPeriod_commute
    (A : ι → (ι → ℂ) → E →L[ℂ] E) (r : ι → ℝ) (m n : ι → ℤ) :
    Commute (logarithmicSolutionPeriod A r m) (logarithmicSolutionPeriod A r n) := by
  show _ * _ = _ * _
  rw [← logarithmicSolutionPeriod_add, ← logarithmicSolutionPeriod_add, add_comm m n]

/-- On logarithmic half-planes, evaluation embeds the solution space in the value space. -/
theorem finiteDimensional_logarithmicSystemSolutions
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    (A : ι → (ι → ℂ) → E →L[ℂ] E) (r : ι → ℝ)
    (hA : ∀ i, ContinuousOn (A i) (puncturedPolydisc r)) :
    FiniteDimensional ℂ (restrictedHolomorphicSystemSolutions
      (fun i w => A i (coordinateExp w)) (logarithmicDomain r)) := by
  let x : logarithmicDomain r := ⟨fun i => ((r i - 1 : ℝ) : ℂ), fun i => by
    simp only [Complex.ofReal_re]
    exact sub_lt_self _ zero_lt_one⟩
  exact finiteDimensional_restrictedHolomorphicSystemSolutions (convex_logarithmicDomain r)
    (fun i => (hA i).comp continuous_coordinateExp.continuousOn (mapsTo_coordinateExp r)) x

end Action

end Langlands.Analysis
