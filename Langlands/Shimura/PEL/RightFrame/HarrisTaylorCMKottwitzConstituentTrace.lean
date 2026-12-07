import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSliceConstituent
import Langlands.Shimura.PEL.HarrisKottwitzRealInputs
import Langlands.Shimura.PEL.HarrisKottwitzNormOneHilbert
import Langlands.Analysis.ContinuousCharacterReal
import Langlands.TraceFormula.L2Factorization.MultiplicitySpace

/-! # Traces of centrally covariant real tests on irreducible level-fixed constituents

Let `f` be a real test function that is covariant under the whole real centre through a
character `χ`, and let `W` be an irreducible closed subspace, under the real translations by
`G₁`, of the level-`J` vectors of `L²(Λ \ (G₁ × G(𝔸_f)))`. Each central norm-one point acts on
`W` by a scalar (Schur's lemma). If one of these scalars is not the value of `χ⁻¹`, the operator
`∫ f(a) α(a) da` on `W` vanishes. Otherwise `W` is unitarily equivalent to a `RealRepresentation`
with central character `χ⁻¹`, so a prescribed trace for that representation is the trace of the
integrated operator on `W`. -/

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

open KottwitzReal

/-! ## Integrated operators under a scalar point -/

section Vanishing

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G)
  [μ.IsMulLeftInvariant] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [CompleteSpace X]

/-- Let `z` act by the scalar `c` and let `f (z g) = d f(g)`. If `d c ≠ 1`, every integral
`∫ f(g) β(g) x dμ(g)` against a left-invariant measure vanishes. -/
theorem integral_smul_action_eq_zero_of_scalar (β : G →* (X →L[ℂ] X)) (f : G → ℂ) (z : G)
    (c d : ℂ) (hz : ∀ x, β z x = c • x) (hf : ∀ g, f (z * g) = d * f g) (hdc : d * c ≠ 1)
    (x : X) : ∫ g, f g • β g x ∂μ = 0 := by
  have h : ∫ g, f g • β g x ∂μ = (d * c) • ∫ g, f g • β g x ∂μ := by
    calc ∫ g, f g • β g x ∂μ = ∫ g, f (z * g) • β (z * g) x ∂μ :=
          (integral_mul_left_eq_self (fun g => f g • β g x) z).symm
      _ = ∫ g, (d * c) • (f g • β g x) ∂μ := by
          congr 1
          ext g
          rw [hf, map_mul, mul_apply_eq_comp, hz, smul_smul, smul_smul]
          congr 1
          ring
      _ = (d * c) • ∫ g, f g • β g x ∂μ := integral_smul _ _
  have h' : (1 - d * c) • ∫ g, f g • β g x ∂μ = 0 := by
    rw [sub_smul, one_smul, ← h, sub_self]
  exact (smul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr (Ne.symm hdc))

end Vanishing

/-! ## Central points on an irreducible subspace -/

section Schur

variable {G : Type*} [Group G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Schur's lemma for central points.** On a nonzero closed subspace that is invariant and
irreducible under a unitary action, a point commuting with the whole group acts by a scalar. -/
theorem exists_smul_of_commute (α : G →* (H →L[ℂ] H))
    (hα : ∀ g x y, inner ℂ (α g x) (α g y) = inner ℂ x y)
    (W : Submodule ℂ H) [CompleteSpace W] (hW : ∀ g, ∀ x ∈ W, α g x ∈ W)
    (hWirr : ∀ U : Submodule ℂ H, U ≤ W → IsClosed (U : Set H) →
      (∀ g, ∀ x ∈ U, α g x ∈ U) → U = ⊥ ∨ U = W) (hW0 : W ≠ ⊥)
    (z : G) (hz : ∀ g, z * g = g * z) : ∃ c : ℂ, ∀ x ∈ W, α z x = c • x := by
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  let w₀ : W := ((‖w‖⁻¹ : ℝ) : ℂ) • ⟨w, hwW⟩
  have hw₀ : ‖w₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)
  let Z : Archimedean.boundedIntertwiners (restrictAction α W hW) (restrictAction α W hW) :=
    ⟨restrictAction α W hW z, fun g y => by
      rw [← mul_apply_eq_comp, ← map_mul, hz g, map_mul,
        mul_apply_eq_comp]⟩
  obtain ⟨c, hc⟩ := boundedIntertwiners_self_eq_smul α W hW hα hWirr w₀ hw₀ Z
  refine ⟨c, fun x hx => ?_⟩
  exact congrArg (fun T : W →L[ℂ] W => (T ⟨x, hx⟩ : H)) hc

end Schur

/-! ## The positive scalar part of a continuous central character -/

section ScalarCharacter

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A)

end ScalarCharacter

/-! ## Irreducible level-fixed constituents -/

section Constituent

open NumberField AlgebraInvolution
open scoped Classical

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G₁" => (normOne D.rationalInvolution)
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "Gℝ" => AlgebraInvolution.Points D.rationalInvolution ℝ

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
  [μH.IsHaarMeasure] [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))
  (hpos : ∀ g : normOne D.rationalInvolution, 0 < (multiplier D.rationalInvolution g.val : ℝ))

local notation "V" => Lp ℂ 2 ν
local notation "α" => quotientRealAction D.rationalInvolution μH ν hν

/-- The central norm-one points act on `W` through the character `χ` of the real centre:
`α(z) x = χ(z) x` for every central `z ∈ G₁` and every `x ∈ W`. -/
def HasNormOneCentralCharacter (W : Submodule ℂ V) (χ : Subgroup.center (Gℝ) →* ℂˣ) : Prop :=
  ∀ (z : Subgroup.center (Gℝ)) (hz : (z : Gℝ) ∈ normOne σ), ∀ x ∈ W, α ⟨z, hz⟩ x = (χ z : ℂ) • x

/-- **Vanishing for the other central characters.** Let `f` be a real test function covariant
under the real centre through `χ`, and `W` a nonzero complete subspace of `V`, invariant and
irreducible under `α`. If the central norm-one points do not act on `W` through `χ⁻¹`, the
integrated operator `y ↦ ∫ f(a) α(a) y dμ₁(a)` on `W` vanishes for every left-invariant
measure `μ₁` on `G₁`. -/
theorem integral_eq_zero_of_not_hasNormOneCentralCharacter
    (W : Submodule ℂ V) [CompleteSpace W] (hW0 : W ≠ ⊥)
    (hW : ∀ (a : G₁), ∀ x ∈ W, α a x ∈ W)
    (hWirr : ∀ U : Submodule ℂ V, U ≤ W → IsClosed (U : Set V) →
      (∀ (a : G₁), ∀ x ∈ U, α a x ∈ U) → U = ⊥ ∨ U = W)
    {χ : Subgroup.center (Gℝ) →* ℂˣ} (fInf : TestFunction σ χ)
    (hcov : IsCentrallyCovariant D fInf) (hω : ¬ HasNormOneCentralCharacter D μH ν hν W χ⁻¹)
    (μ₁ : Measure G₁) [μ₁.IsMulLeftInvariant] (y : W) :
    ∫ a : G₁, fInf.toFun a.val • restrictAction α W hW a y ∂μ₁ = 0 := by
  unfold HasNormOneCentralCharacter at hω
  push Not at hω
  obtain ⟨z, hz, x, hx, hne⟩ := hω
  obtain ⟨c, hc⟩ := exists_smul_of_commute α (inner_quotientRealAction σ μH ν hν) W hW hWirr
    hW0 ⟨z, hz⟩ (fun g => Subtype.ext (Subgroup.mem_center_iff.mp z.2 g.val).symm)
  have hdc : (χ z : ℂ) * c ≠ 1 := by
    intro h
    apply hne
    rw [hc x hx, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, ← eq_inv_of_mul_eq_one_right h]
  exact integral_smul_action_eq_zero_of_scalar μ₁ (restrictAction α W hW)
    (fun a => fInf.toFun a.val) ⟨z, hz⟩ c (χ z) (fun y => Subtype.ext (hc y y.2))
    (fun g => hcov z g.val) hdc y

include hpos in
/-- **Vanishing or matching central character.** Let `f` be a real test function covariant
under the real centre through `χ`, with `χ` continuous, and `W` a nonzero complete subspace of
level-`J` vectors, invariant and irreducible under `α`. Either the integrated operator
`y ↦ ∫ f(a) α(a) y da` on `W` vanishes for every left-invariant measure on `G₁`, or `W` is
unitarily equivalent, on `G₁`, to a `RealRepresentation` with central character `χ⁻¹`. -/
theorem integral_levelFixed_eq_zero_or_realRepresentation (hJ : IsCompact (J : Set Gf))
    (W : Submodule ℂ V) [CompleteSpace W]
    (hWJ : W ≤ quotientLevelFixed σ μH ν hν J.toSubgroup) (hW0 : W ≠ ⊥)
    (hW : ∀ (a : G₁), ∀ x ∈ W, α a x ∈ W)
    (hWirr : ∀ U : Submodule ℂ V, U ≤ W → IsClosed (U : Set V) →
      (∀ (a : G₁), ∀ x ∈ U, α a x ∈ U) → U = ⊥ ∨ U = W)
    {χ : Subgroup.center (Gℝ) →* ℂˣ} (hχ : Continuous χ) (fInf : TestFunction σ χ)
    (hcov : IsCentrallyCovariant D fInf) :
    (∀ (μ₁ : Measure G₁) [μ₁.IsMulLeftInvariant] (y : W),
        ∫ a : G₁, fInf.toFun a.val • restrictAction α W hW a y ∂μ₁ = 0) ∨
      ∃ ρ : RealRepresentation.{0, 0, 0, 0} D C, HasCentralCharacter σ ρ.linearAction χ⁻¹ ∧
        ∃ e : W ≃ₗᵢ[ℂ] ρ.Space, ∀ (a : G₁) (y : W),
          e (restrictAction α W hW a y) = ρ.action a.val (e y) := by
  have hχi : Continuous (χ⁻¹ : Subgroup.center (Gℝ) →* ℂˣ) := continuous_inv.comp hχ
  by_cases hω : HasNormOneCentralCharacter D μH ν hν W χ⁻¹
  · right
    obtain ⟨s, hs⟩ := exists_hasDerivAt_scalarCharacter σ χ⁻¹ hχi
    exact exists_realRepresentation_levelFixed D C μH ν hν J hpos hJ W hWJ hW0 hW hWirr χ⁻¹ s
      hχi hs hω
  · left
    intro μ₁ _ y
    exact integral_eq_zero_of_not_hasNormOneCentralCharacter D μH ν hν W hW0 hW hWirr fInf hcov
      hω μ₁ y

include hpos in
/-- **Traces of a centrally covariant real test on an irreducible level-fixed constituent.**
Let `f` be a real test function covariant under the real centre through the continuous
character `χ`, `μ₁` a left-invariant measure on `G₁`, and suppose that every
`RealRepresentation` `P` with central character `χ⁻¹` has trace `t(P)` for `f`, in the sense of
`RealRepresentation.HasTrace`. Let `W` be a nonzero complete subspace of level-`J` vectors,
invariant and irreducible under `α`. Then the operator `X_W : y ↦ ∫ f(a) α(a) y dμ₁(a)` on `W`
is trace class, and either `X_W = 0` or `X_W` has trace `t(ρ)` for a `RealRepresentation` `ρ`
with central character `χ⁻¹` unitarily equivalent to `W` on `G₁`. -/
theorem exists_integral_traceClass_levelFixed (hJ : IsCompact (J : Set Gf))
    (W : Submodule ℂ V) [CompleteSpace W]
    (hWJ : W ≤ quotientLevelFixed σ μH ν hν J.toSubgroup) (hW0 : W ≠ ⊥)
    (hW : ∀ (a : G₁), ∀ x ∈ W, α a x ∈ W)
    (hWirr : ∀ U : Submodule ℂ V, U ≤ W → IsClosed (U : Set V) →
      (∀ (a : G₁), ∀ x ∈ U, α a x ∈ U) → U = ⊥ ∨ U = W)
    {χ : Subgroup.center (Gℝ) →* ℂˣ} (hχ : Continuous χ) (fInf : TestFunction σ χ)
    (hcov : IsCentrallyCovariant D fInf) (μ₁ : Measure G₁) [μ₁.IsMulLeftInvariant]
    (t : RealRepresentation.{0, 0, 0, 0} D C → ℂ)
    (htrace : ∀ P : RealRepresentation.{0, 0, 0, 0} D C,
      HasCentralCharacter σ P.linearAction χ⁻¹ → P.HasTrace μ₁ fInf.toFun (t P)) :
    ∃ XW : W →L[ℂ] W, IsTraceClass XW ∧
      (∀ y : W, XW y = ∫ a : G₁, fInf.toFun a.val • restrictAction α W hW a y ∂μ₁) ∧
      (XW = 0 ∨ ∃ ρ : RealRepresentation.{0, 0, 0, 0} D C,
        HasCentralCharacter σ ρ.linearAction χ⁻¹ ∧ operatorTrace XW = t ρ ∧
        ∃ e : W ≃ₗᵢ[ℂ] ρ.Space, ∀ (a : G₁) (y : W),
          e (restrictAction α W hW a y) = ρ.action a.val (e y)) := by
  rcases integral_levelFixed_eq_zero_or_realRepresentation D C μH ν hν J hpos hJ W hWJ hW0 hW
      hWirr hχ fInf hcov with h0 | ⟨ρ, hρ, e, he⟩
  · exact ⟨0, isTraceClass_zero, fun y => (h0 μ₁ y).symm, Or.inl rfl⟩
  · obtain ⟨T, hT, htr, hTint⟩ := exists_integral_traceClass_of_linearIsometryEquiv μ₁ e
      (fun a => restrictAction α W hW a) (fun a => ρ.action a.val) he (fun a => fInf.toFun a.val)
      (t ρ) (htrace ρ hρ)
    exact ⟨T, hT, fun y => (hTint y).2, Or.inr ⟨ρ, hρ, htr, e, he⟩⟩

end Constituent

end Langlands.Shimura.KottwitzGlobal
