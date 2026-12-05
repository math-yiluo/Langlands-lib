import Langlands.Representation.NormalizedIntertwining.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Regular functions of the parameter are entire

The values `b(χ_t)` of a regular function `b` of the parameter characters (a Laurent
polynomial in the `q^{-t_i}`) form an entire function of `t ∈ ℂ^ι`, and so does the
function `u ↦ conj(b(χ_{ū}))`. See the paired Markdown.
-/

noncomputable section

open Complex

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Plancherel

universe uF

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The exponential form `exp(-∑_i t_i log q · ord(x_i))` of the evaluation of the parameter
character `χ_t` at `x`. -/
def parameterExponential {ι : Type} [Fintype ι] (x : ι → F.Carrierˣ) (t : ι → ℂ) : ℂ :=
  Complex.exp (∑ i, -(t i) * ((Real.log T.residueCardinality : ℂ) *
    (T.ord (x i : F.Carrier) : ℂ)))

theorem parameterCharacter_apply_eq {ι : Type} [Fintype ι] (t : ι → ℂ) (x : ι → F.Carrierˣ) :
    letI := T.topology
    ((parameterCharacter T t x : ℂˣ) : ℂ) = parameterExponential T x t := by
  let := T.topology
  change ((∏ i, T.unramifiedCharacter
      (LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos (t i))
      (x i) : ℂˣ) : ℂ) = _
  rw [parameterExponential, Complex.exp_sum, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [T.unramifiedCharacter_apply, Units.val_zpow_eq_zpow_val]
  change (Complex.exp (-(t i) * (Real.log T.residueCardinality : ℂ))) ^ T.ord (x i : F.Carrier) = _
  rw [← Complex.exp_int_mul]
  congr 1
  ring

theorem analyticOnNhd_parameterExponential {ι : Type} [Fintype ι] (x : ι → F.Carrierˣ) :
    AnalyticOnNhd ℂ (parameterExponential T x) Set.univ := by
  intro t _
  apply AnalyticAt.cexp
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt t).neg.mul
    analyticAt_const

theorem conj_parameterExponential {ι : Type} [Fintype ι] (x : ι → F.Carrierˣ) (u : ι → ℂ) :
    starRingEnd ℂ (parameterExponential T x (fun i => starRingEnd ℂ (u i))) =
      parameterExponential T x u := by
  rw [parameterExponential, parameterExponential, ← Complex.exp_conj, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_neg, Complex.conj_conj, Complex.conj_ofReal, map_intCast]

/-- The two analytic properties of a function `b` on the parameter characters: the values at
`χ_t` are entire in `t`, and `u ↦ conj(b(χ_{ū}))` is entire. -/
def IsEntireOnParameters {ι : Type} [Fintype ι]
    (b : ParameterCharacter T ι → ℂ) : Prop :=
  AnalyticOnNhd ℂ (fun t => b (parameterPoint T t)) Set.univ ∧
    AnalyticOnNhd ℂ
      (fun u : ι → ℂ => starRingEnd ℂ (b (parameterPoint T fun i => starRingEnd ℂ (u i))))
      Set.univ

theorem isEntireOnParameters_regular {ι : Type} [Fintype ι] (b : RegularFunction T ι) :
    IsEntireOnParameters T b.val := by
  let := T.topology
  obtain ⟨b, hb⟩ := b
  change b ∈ Algebra.adjoin ℂ (Set.range (unramifiedEvaluation (parameterNorms T ι))) at hb
  show IsEntireOnParameters T b
  unfold IsEntireOnParameters
  induction hb using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨x, rfl⟩ := hf
    constructor
    · have h : (fun t => unramifiedEvaluation (parameterNorms T ι) x (parameterPoint T t)) =
          parameterExponential T x := by
        funext t
        exact parameterCharacter_apply_eq T t x
      rw [h]
      exact analyticOnNhd_parameterExponential T x
    · have h : (fun u : ι → ℂ => starRingEnd ℂ (unramifiedEvaluation (parameterNorms T ι) x
          (parameterPoint T fun i => starRingEnd ℂ (u i)))) = parameterExponential T x := by
        funext u
        change starRingEnd ℂ ((parameterCharacter T (fun i => starRingEnd ℂ (u i)) x : ℂˣ) : ℂ) = _
        rw [parameterCharacter_apply_eq, conj_parameterExponential]
      rw [h]
      exact analyticOnNhd_parameterExponential T x
  | algebraMap r =>
    constructor
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const (v := starRingEnd ℂ r)
  | add f g _ _ hf hg =>
    constructor
    · exact hf.1.add hg.1
    · have h : (fun u : ι → ℂ => starRingEnd ℂ ((f + g) (parameterPoint T fun i => starRingEnd ℂ (u i)))) =
          fun u : ι → ℂ => starRingEnd ℂ (f (parameterPoint T fun i => starRingEnd ℂ (u i))) +
            starRingEnd ℂ (g (parameterPoint T fun i => starRingEnd ℂ (u i))) := by
        funext u
        simp only [Pi.add_apply, map_add]
      rw [h]
      exact hf.2.add hg.2
  | mul f g _ _ hf hg =>
    constructor
    · exact hf.1.mul hg.1
    · have h : (fun u : ι → ℂ => starRingEnd ℂ ((f * g) (parameterPoint T fun i => starRingEnd ℂ (u i)))) =
          fun u : ι → ℂ => starRingEnd ℂ (f (parameterPoint T fun i => starRingEnd ℂ (u i))) *
            starRingEnd ℂ (g (parameterPoint T fun i => starRingEnd ℂ (u i))) := by
        funext u
        simp only [Pi.mul_apply, map_mul]
      rw [h]
      exact hf.2.mul hg.2

/-- The values `b(χ_t)` of a regular function are entire in `t`. -/
theorem analyticOnNhd_regularEval {ι : Type} [Fintype ι] (b : RegularFunction T ι) :
    AnalyticOnNhd ℂ (fun t => regularEval T b t) Set.univ :=
  (isEntireOnParameters_regular T b).1

/-- `u ↦ conj(b(χ_{ū}))` is entire for a regular function `b`. -/
theorem analyticOnNhd_conj_regularEval_conj {ι : Type} [Fintype ι] (b : RegularFunction T ι) :
    AnalyticOnNhd ℂ
      (fun u : ι → ℂ => starRingEnd ℂ (regularEval T b fun i => starRingEnd ℂ (u i)))
      Set.univ :=
  (isEntireOnParameters_regular T b).2

end Langlands.NormalizedIntertwining
