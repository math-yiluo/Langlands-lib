import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzConstituentTrace
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCompactTrace

/-! # The spectral expansion of the geometric side for a centrally covariant real test

The geometric side of Kottwitz's trace formula (4.1) for the compact quotient test
`f ⊗ φ` is the sum, over the irreducible summands `P` of `L²(Λ \ (G₁ × G(𝔸_f)))`, of the traces of
the test compressed to `P`. For a real test `f` covariant under the whole real centre through
`χ`, each such term is zero or the product of the prescribed trace `t(ρ_P)` of `f` on a
`RealRepresentation` `ρ_P` with central character `χ⁻¹` and the trace of the finite test on the
multiplicity space of `ρ_P` in `P`. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open MeasureTheory Set
open Langlands.Analysis.OperatorIdeals
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.TraceFormula.L2Factorization
open Langlands.TraceFormula.IsotypicTrace

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal LevelHecke

/-- A nonzero subspace of a normed space contains a unit vector. -/
theorem exists_norm_eq_one_of_ne_bot {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {W : Submodule ℂ X} (hW0 : W ≠ ⊥) : ∃ w₀ : W, ‖w₀‖ = 1 := by
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • ⟨w, hwW⟩, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)

section Expansion

open NumberField AlgebraInvolution Langlands.GroupScheme
open scoped Classical

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G₁" => (normOne D.rationalInvolution)
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "Gℝ" => AlgebraInvolution.Points D.rationalInvolution ℝ
local notation "H" => QuotientPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance :
    MeasurableSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution) :=
  borel (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)
private local instance : BorelSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution) :=
  ⟨rfl⟩

variable (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)
  [T2Space (QuotientPoints D.rationalInvolution)]
  [LocallyCompactSpace (QuotientPoints D.rationalInvolution)]
  [SecondCountableTopology (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))
  (hpos : ∀ g : normOne D.rationalInvolution, 0 < (multiplier D.rationalInvolution g.val : ℝ))

local notation "V" => Lp ℂ 2 ν
local notation "π" => quotientRightRegular Λ ν hν.right_invariant
local notation "α" => quotientRealAction D.rationalInvolution μH ν hν

/-- The real test integrated against the real translations is a bounded operator on `V`. -/
theorem exists_realIntegratedOperator {χ : Subgroup.center (Gℝ) →* ℂˣ} (fInf : TestFunction σ χ)
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] :
    ∃ X : V →L[ℂ] V, ∀ x, X x = ∫ a, fInf.toFun a.val • α a x ∂μ₁ := by
  let : T2Space (LeftQuotient Λ) := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  have hnorm : ∀ (a : G₁) (x : V), ‖α a x‖ = ‖x‖ := fun a x =>
    norm_quotientRightRegular_apply Λ ν hν.right_invariant ((a, 1) : H) x
  have hcont : ∀ x : V, Continuous fun a : G₁ => α a x := fun x =>
    (continuous_quotientRightRegular_apply Λ ν hν.right_invariant x).comp
      (continuous_id.prodMk continuous_const)
  have hint : Integrable (fun a : G₁ => fInf.toFun a.val) μ₁ :=
    ((continuous_of_isSmoothReal σ fInf.smooth).comp
      continuous_subtype_val).integrable_of_hasCompactSupport fInf.compact
  exact ⟨Langlands.Analysis.integratedIsometricAction μ₁ α hnorm
    (fun x => (hcont x).aestronglyMeasurable) _ hint, fun x => rfl⟩

/-- The finite test integrated against the finite translations is a bounded operator on `V`. -/
theorem exists_finiteIntegratedOperator (χ : Subgroup.center (Gℝ) →* ℂˣ) {R : Type*}
    [CommRing R] (emb : R →+* ℂ) (hJ : IsCompact (J : Set Gf)) (w : Gf ⧸ J.toSubgroup →₀ R)
    (μf : Measure Gf) [μf.IsHaarMeasure] :
    ∃ Y : V →L[ℂ] V, ∀ x, Y x =
      ∫ g, compactFiniteTest σ χ J.toSubgroup emb J.isOpen hJ w g • π ((1, g) : H) x ∂μf := by
  let : T2Space (LeftQuotient Λ) := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  let β : Gf →* (V →L[ℂ] V) := (π).comp (MonoidHom.inr G₁ Gf)
  have hnorm : ∀ (g : Gf) (x : V), ‖β g x‖ = ‖x‖ := fun g x =>
    norm_quotientRightRegular_apply Λ ν hν.right_invariant ((1, g) : H) x
  have hcont : ∀ x : V, Continuous fun g : Gf => β g x := fun x =>
    (continuous_quotientRightRegular_apply Λ ν hν.right_invariant x).comp
      (continuous_const.prodMk continuous_id)
  let b := compactFiniteTest σ χ J.toSubgroup emb J.isOpen hJ w
  have hint : Integrable b μf := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  exact ⟨Langlands.Analysis.integratedIsometricAction μf β hnorm
    (fun x => (hcont x).aestronglyMeasurable) b hint, fun x => rfl⟩

/-- The term of the summand `P` of the spectral decomposition `S` in the trace of the compact
quotient test of the real test `fInf` and the level-`J` Hecke element `w`: the trace of the
compression to `P` of the integrated action of that test on `V`. -/
def summandGeometricTerm {χ : Subgroup.center (Gℝ) →* ℂˣ} (fInf : TestFunction σ χ)
    {R : Type*} [CommRing R] (emb : R →+* ℂ) (hJ : IsCompact (J : Set Gf))
    (w : LevelHeckeAlgebra R J.toSubgroup) (S : QuotientSpectrum σ μH ν hν) (P : S.summands) :
    ℂ :=
  S.traceCompression P (quotientIntegratedAction σ μH ν hν
    (compactQuotientTest σ χ J.toSubgroup emb J.isOpen hJ fInf w.1))

include hpos in
/-- **Spectral expansion of the geometric side.** Let `f` be a real test function covariant
under the real centre through the continuous character `χ`, and suppose that every
`RealRepresentation` `P` with central character `χ⁻¹` has trace `t(P)` for `f` with respect to
the Haar measure `μ₁` on `G₁`. Let `μ_f` be a Haar measure on `G(𝔸_f)` giving the compact open
subgroup `J` volume one, with `μ_H = μ₁ × μ_f`, and let `Y` be the level-`J` Hecke element `w`
integrated against the finite translations. Then the geometric side of the compact quotient test
of `f` and `w` is the absolutely convergent sum of the terms `c(P) = summandGeometricTerm … P`
over the summands `P` of a spectral decomposition, and each `c(P)` is zero or is
`t(ρ) · tr(Y | M_W)`. Here `W ≤ P` is an
irreducible closed subspace of level-`J` vectors under `G₁` with a unit vector `w₀`, `ρ` is a
`RealRepresentation` with central character `χ⁻¹` unitarily equivalent to `W` on `G₁`, and
`tr(Y | M_W)` is the `multiplicityTrace` of `Y` on the multiplicity space of `W` in `P`. -/
theorem geometricValue_hasSum_constituentTraces
    (hG : IsConnectedReductive D.rationalGroupScheme)
    {χ : Subgroup.center (Gℝ) →* ℂˣ} (hχ : Continuous χ) (fInf : TestFunction σ χ)
    (hcov : IsCentrallyCovariant D fInf)
    {R : Type*} [CommRing R] (emb : R →+* ℂ) (hJ : IsCompact (J : Set Gf))
    (w : LevelHeckeAlgebra R J.toSubgroup)
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (μf : Measure Gf) [μf.IsHaarMeasure]
    (hvol : μf (J : Set Gf) = 1)
    (hμ : Measure.map (orbitProductCoordinates σ) (μ₁.prod μf) = μH)
    (t : RealRepresentation.{0, 0, 0, 0} D C → ℂ)
    (htrace : ∀ P : RealRepresentation.{0, 0, 0, 0} D C,
      HasCentralCharacter σ P.linearAction χ⁻¹ → P.HasTrace μ₁ fInf.toFun (t P))
    (Γ : GeometricSide σ μH fInf.toFun (fun y => emb (w.1 y)))
    (S : QuotientSpectrum σ μH ν hν) (Y : V →L[ℂ] V)
    (hY : ∀ x, Y x =
      ∫ g, compactFiniteTest σ χ J.toSubgroup emb J.isOpen hJ w.1 g • π ((1, g) : H) x ∂μf) :
    Summable (fun P => ‖summandGeometricTerm D μH ν hν J fInf emb hJ w S P‖) ∧
      HasSum (summandGeometricTerm D μH ν hν J fInf emb hJ w S) Γ.value ∧
      ∀ P : S.summands, summandGeometricTerm D μH ν hν J fInf emb hJ w S P = 0 ∨
        ∃ (W : Submodule ℂ V) (_ : CompleteSpace W) (hW : ∀ (a : G₁), ∀ x ∈ W, α a x ∈ W)
          (hWirr : ∀ U : Submodule ℂ V, U ≤ W → IsClosed (U : Set V) →
            (∀ (a : G₁), ∀ x ∈ U, α a x ∈ U) → U = ⊥ ∨ U = W)
          (w₀ : W) (hw₀ : ‖w₀‖ = 1),
          W ≤ P.val ⊓ quotientLevelFixed σ μH ν hν J.toSubgroup ∧
          ∃ ρ : RealRepresentation.{0, 0, 0, 0} D C,
            HasCentralCharacter σ ρ.linearAction χ⁻¹ ∧
            (∃ e : W ≃ₗᵢ[ℂ] ρ.Space, ∀ (a : G₁) (y : W),
              e (restrictAction α W hW a y) = ρ.action a.val (e y)) ∧
            summandGeometricTerm D μH ν hν J fInf emb hJ w S P =
              t ρ * multiplicityTrace S P W hW hWirr w₀ hw₀ Y := by
  let F := compactQuotientTest σ χ J.toSubgroup emb J.isOpen hJ fInf w.1
  let B := quotientIntegratedAction σ μH ν hν F
  have hBtc : IsTraceClass B := D.isTraceClass_compactQuotientTest μH ν hν hG fInf emb J hJ w.1
  have hΓ : Γ.value = operatorTrace B :=
    D.geometricValue_eq_compactQuotientTrace μH ν hν hG fInf emb J hJ w.1 Γ
  obtain ⟨hsumm, hsum⟩ := S.trace_hasSum B hBtc
  obtain ⟨X, hX⟩ := exists_realIntegratedOperator D μH ν hν fInf μ₁
  refine ⟨hsumm, hΓ ▸ hsum, fun P => ?_⟩
  by_cases hP : P.val ⊓ quotientLevelFixed σ μH ν hν J.toSubgroup = ⊥
  · exact Or.inl (traceCompression_eq_zero_of_inf_levelFixed_eq_bot emb J hJ fInf w S P hP)
  obtain ⟨W, hWle, hW0, hWc, hW, hWirr⟩ :=
    exists_irreducible_real_le_summand J hJ μ₁ μf hvol hμ S P hP
  have : CompleteSpace W := hWc.completeSpace_coe
  obtain ⟨w₀, hw₀⟩ := exists_norm_eq_one_of_ne_bot hW0
  obtain ⟨XW, hXWtc, hXW, hXW0 | ⟨ρ, hρ, htr, e, he⟩⟩ :=
    exists_integral_traceClass_levelFixed D C μH ν hν J hpos hJ W (hWle.trans inf_le_right) hW0
      hW hWirr hχ fInf hcov μ₁ t htrace
  · have hmul := traceCompression_eq_mul emb J hJ fInf w.1 μ₁ μf hμ hBtc S P W hW hWirr
      (hWle.trans inf_le_left) w₀ hw₀ X hX Y hY XW hXW hXWtc
    left
    change S.traceCompression P B = 0
    rw [hmul, hXW0, operatorTrace_zero, zero_mul]
  · have hmul := traceCompression_eq_mul emb J hJ fInf w.1 μ₁ μf hμ hBtc S P W hW hWirr
      (hWle.trans inf_le_left) w₀ hw₀ X hX Y hY XW hXW hXWtc
    right
    refine ⟨W, inferInstance, hW, hWirr, w₀, hw₀, hWle, ρ, hρ, ⟨e, he⟩, ?_⟩
    change S.traceCompression P B = _
    rw [hmul, htr]

end Expansion

end Langlands.Shimura.KottwitzGlobal
