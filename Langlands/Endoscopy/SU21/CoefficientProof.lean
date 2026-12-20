import Langlands.Endoscopy.SU21.Coefficient
import Langlands.Endoscopy.SU21.WhittakerProof
import Langlands.Endoscopy.SU21.GammaInductionProof
import Langlands.Endoscopy.SU21.EntireSectionProof
import Langlands.Endoscopy.SU21.IntertwiningContinuationProof
import Langlands.Endoscopy.SU21.CoefficientStripProof
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness

/-! # The meromorphic local coefficient for the nonsplit special unitary group: proof -/

noncomputable section

open MeasureTheory Filter Langlands.HarmonicAnalysis
open scoped Topology

namespace Langlands.Endoscopy.SU21

universe u v

namespace CoefficientContinuation

section Linear

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E]
  [TopologicalSpace E] [MeasurableSpace E]

/-- The Whittaker integral is homogeneous for scalars, without integrability hypotheses. -/
theorem whittaker_smul (ψE : UnitaryAdditiveCharacter E) (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E)) (z : ℂ) (f : group F E → ℂ) :
    whittaker ψE dx dy (z • f) = z * whittaker ψE dx dy f := by
  unfold whittaker
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  simp only [cell, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The regularized Whittaker functional is homogeneous for scalars. -/
theorem regularWhittaker_smul (ψE : UnitaryAdditiveCharacter E) (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E)) (u : E) (z : ℂ) (f : group F E → ℂ) :
    regularWhittaker ψE dx dy u (z • f) = z * regularWhittaker ψE dx dy u f := by
  have h : rightN u 0 (z • f) - z • f = z • (rightN u 0 f - f) := by
    rw [smul_sub]
    rfl
  unfold regularWhittaker
  rw [h, whittaker_smul, mul_div_assoc]

end Linear

section Characters

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [TopologicalSpace F] [IsTopologicalRing F] [TopologicalSpace E] [IsTopologicalRing E]
  [IsModuleTopology F E]

omit [IsTopologicalRing F] in
/-- The reflected character of a unitary character is unitary. -/
theorem norm_reflected {χ : Quasicharacter E} (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (a : Eˣ) :
    ‖(reflected F χ a : ℂ)‖ = 1 := by
  show ‖(((χ (barHom F a))⁻¹ : ℂˣ) : ℂ)‖ = 1
  rw [Units.val_inv_eq_inv_val, norm_inv, hχ, inv_one]

omit [IsTopologicalRing E] in
/-- A nontrivial unitary additive character takes a value different from `1`. -/
theorem exists_ne_one (ψE : UnitaryAdditiveCharacter E) : ∃ u : E, ψE.complex u ≠ 1 := by
  by_contra h
  refine ψE.nontrivial (DFunLike.ext _ _ fun x => Circle.ext ?_)
  have hx : ψE.complex x = 1 := by
    by_contra hx
    exact h ⟨x, hx⟩
  rw [AddChar.one_apply, Circle.coe_one]
  exact hx

end Characters

section Core

variable {F : Type u} {E : Type v}
  [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [FiniteDimensional F E] [IsModuleTopology F E]
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]

/-- The coefficient property follows from the identity on the open strip, by holomorphic
continuation of the Whittaker evaluations and of the intertwining operator. -/
theorem isLocalCoefficient_of_strip (hES : EntireSectionStatement F E)
    (hIC : IntertwiningContinuationStatement F E)
    (ψE : UnitaryAdditiveCharacter E) (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E)) (χ : Quasicharacter E)
    (μ : ContinuousMonoidHom (normOne F E) ℂˣ)
    (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (hμ : ∀ a, ‖(μ a : ℂ)‖ = 1) (C : ℂ → ℂ)
    (hC : MeromorphicOn C Set.univ)
    (hstrip : ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → ∀ u : E, ψE.complex u ≠ 1 →
      ∀ f ∈ induced s χ μ,
        C s * regularWhittaker ψE dx dy u (intertwine dx dy f) = whittaker ψE dx dy f) :
    IsLocalCoefficient ψE dx dy χ μ C := by
  obtain ⟨hlift, -, hW⟩ := hES χ μ hχ hμ
  have hWr := (hES (reflected F χ) μ (norm_reflected hχ) hμ).2.2
  obtain ⟨d₀, hd₀⟩ := hIC dx dy χ μ hχ hμ
  refine ⟨hC, hlift, fun f hf => ⟨⟨d₀, (hd₀ f hf).exists⟩, ?_⟩⟩
  intro d j hdj u hu
  -- the evaluated numerator is entire
  have hj : Differentiable ℂ (fun s => regularWhittaker ψE dx dy u (j s)) := by
    have h := ((hWr ψE dx dy u hu _ hdj.2.1).1).comp differentiable_neg
    simpa [Function.comp_def, neg_neg] using h
  obtain ⟨hA, hAeq⟩ := hW ψE dx dy u hu f hf
  have hB : MeromorphicOn (fun s => regularWhittaker ψE dx dy u (j s) / d s) Set.univ :=
    fun x _ => (hj.analyticAt x).meromorphicAt.div (hdj.1.analyticAt x).meromorphicAt
  refine ⟨hB, fun z => ?_⟩
  -- the equation on a neighbourhood of a point of the strip
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 1 / 2} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hq : (1 / 4 : ℂ) ∈ {s : ℂ | 0 < s.re ∧ s.re < 1 / 2} := by
    constructor <;> norm_num
  have h0 : GenericIntertwining.LocalCoefficientGerm C
      (fun s => regularWhittaker ψE dx dy u (f s))
      (fun s => regularWhittaker ψE dx dy u (j s) / d s) (1 / 4) := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hopen.mem_nhds hq] with s hs
    obtain ⟨hd, hjs⟩ := hdj.2.2 s hs.1
    have hfun : j s = d s • intertwine dx dy (f s) := funext fun g => by rw [hjs g]; rfl
    show C s * (regularWhittaker ψE dx dy u (j s) / d s) = regularWhittaker ψE dx dy u (f s)
    rw [hfun, regularWhittaker_smul, mul_div_cancel_left₀ _ hd, (hAeq s hs.1).2]
    exact hstrip s hs.1 hs.2 u hu (f s) (hf.1 s)
  exact h0.continueOn isPreconnected_univ trivial trivial hC
    (fun x _ => (hA.analyticAt x).meromorphicAt) hB

/-- Two coefficients with the coefficient property agree as punctured germs everywhere. -/
theorem eventuallyEq_of_isLocalCoefficient (hES : EntireSectionStatement F E)
    (ψE : UnitaryAdditiveCharacter E) (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E)) (χ : Quasicharacter E)
    (μ : ContinuousMonoidHom (normOne F E) ℂˣ)
    (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (hμ : ∀ a, ‖(μ a : ℂ)‖ = 1) {C D : ℂ → ℂ}
    (hC : IsLocalCoefficient ψE dx dy χ μ C) (hD : IsLocalCoefficient ψE dx dy χ μ D)
    (z : ℂ) : D =ᶠ[𝓝[≠] z] C := by
  obtain ⟨u, hu⟩ := exists_ne_one ψE
  obtain ⟨Λ, ⟨v, hv, hΛv⟩, -, -, hΛ⟩ := whittakerStatement F E ψE dx dy χ μ hχ hμ 1
  have hv0 : regularWhittaker ψE dx dy u v ≠ 0 := by
    rw [← ((hΛ v hv).2 u hu).2]
    exact hΛv
  obtain ⟨f, hf, hf1⟩ := hC.2.1 1 v hv
  have hA := ((hES χ μ hχ hμ).2.2 ψE dx dy u hu f hf).1
  have hne : ∀ᶠ s in 𝓝[≠] z, regularWhittaker ψE dx dy u (f s) ≠ 0 := by
    rcases (hA.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have hon : AnalyticOnNhd ℂ (fun s => regularWhittaker ψE dx dy u (f s)) Set.univ :=
        fun x _ => hA.analyticAt x
      have h1 := hon.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ z) h (Set.mem_univ 1)
      apply hv0
      rw [← hf1]
      exact h1
    · exact h
  obtain ⟨d, j, hdj⟩ := (hD.2.2 f hf).1
  exact (((hD.2.2 f hf).2 d j hdj u hu).2 z).unique (((hC.2.2 f hf).2 d j hdj u hu).2 z) hne

end Core

end CoefficientContinuation

open CoefficientContinuation in
/-- AGIKMS Proposition 2.7.4 in meromorphic form: the coefficient factor is the local
coefficient, and it is unique as a meromorphic germ at every point. -/
theorem coefficientStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (E : PadicField.{v} p) (TF : F.TopologicalData) (TE : E.TopologicalData)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier] :
    CoefficientStatement F E TF TE := by
  let := TF.topology
  let := TE.topology
  let := TF.valuativeRel
  let := TE.valuativeRel
  let := TF.localField
  let := TE.localField
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let : CharZero E.Carrier := Algebra.charZero_of_charZero (Padic p) E.Carrier
  let : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := LocalFieldTopology.totallyDisconnectedSpace E.Carrier
  let := borel F.Carrier
  let := borel E.Carrier
  have : BorelSpace F.Carrier := ⟨rfl⟩
  have : BorelSpace E.Carrier := ⟨rfl⟩
  intro _ ψ dx dy dz hdx hdy hdz χ μ η hχ hμ hη ψE C
  have hstrip := coefficientStrip F E TF TE ψ dx dy dz hdx hdy hdz χ μ η hχ hμ hη
  have hC : MeromorphicOn C Set.univ := fun x _ =>
    ((MeromorphicAt.const _ x).mul (NormInduction.meromorphicOn_tateGamma TE _ _ _ x trivial)).mul
      ((NormInduction.meromorphicOn_tateGamma TF _ _ _ (2 * x) trivial).comp_analyticAt
        (by fun_prop : AnalyticAt ℂ (fun s : ℂ => 2 * s) x))
  have hE := entireSection F.Carrier E.Carrier
  have hI := intertwiningContinuation F.Carrier E.Carrier
  have hL := isLocalCoefficient_of_strip hE hI ψE dz dy χ μ hχ hμ C hC
    fun s h0 h1 u hu f hf => ((hstrip s h0 h1).2 u hu (C s)).2 rfl f hf
  exact ⟨hL, fun D hD z => eventuallyEq_of_isLocalCoefficient hE ψE dz dy χ μ hχ hμ hL hD z⟩

end Langlands.Endoscopy.SU21
