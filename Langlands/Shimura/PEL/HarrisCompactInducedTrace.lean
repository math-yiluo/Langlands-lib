import Langlands.Analysis.Meromorphic.PiOperatorAssembly
import Langlands.Representation.Archimedean.ContinuousCoinducedHilbertTrace
import Langlands.Shimura.PEL.HarrisCompactLeftFinite
import Langlands.Shimura.PEL.HarrisIntegralTraceExtensionInputs

/-!
# Compact-picture traces of Harris test functions

An entire compact-picture trace agrees at every parameter admitting a dense
equivariant realization in a finite Hilbert sum with the sum of the constituent
traces. Imaginary-parameter realizations of this kind give a `BasicTraceFamily`.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 250000

noncomputable section

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution NumberField MeasureTheory MeasureTheory.Measure ContRepresentation
open Langlands.Analysis.Meromorphic Langlands.Analysis.OperatorIdeals Langlands.Archimedean

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => D.rationalInvolution.Points ℝ
local notation "G₁" => ↥(normOne D.rationalInvolution)

section HilbertSum

variable {m : ℕ} (Q : Fin m → RealRepresentation.{u,v,w,h} D C)

local notation "SumFiber" => (fun i => (Q i).Space)
local notation "H" => PiLp 2 SumFiber

/-- The norm-one group acts componentwise on the finite Hilbert sum. -/
def normOneHilbertSumAction : G₁ →* (H →L[ℂ] H) where
  toFun g := piAssemble fun i => (Q i).action g.val ∘L PiLp.proj 2 SumFiber i
  map_one' := by
    ext x i
    change (Q i).action 1 (x i) = x i
    simp
  map_mul' g g' := by
    ext x i
    change (Q i).action (g.val * g'.val) (x i) =
      (Q i).action g.val ((Q i).action g'.val (x i))
    rw [_root_.map_mul]
    rfl

@[simp]
theorem normOneHilbertSumAction_apply (g : G₁) (x : H) (i : Fin m) :
    normOneHilbertSumAction D C Q g x i = (Q i).action g.val (x i) :=
  rfl

variable {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
  (μ : Measure (normOne D.rationalInvolution)) [IsFiniteMeasureOnCompacts μ]
  (f : TestFunction D.rationalInvolution χ)

private def hilbertSumIntegratedTestFunction : H →L[ℂ] H :=
  piAssemble fun i => (Q i).integratedTestFunction μ f ∘L PiLp.proj 2 SumFiber i

private theorem hilbertSumIntegratedTestFunction_apply (x : H) :
    hilbertSumIntegratedTestFunction D C Q μ f x =
      ∫ g : normOne D.rationalInvolution,
        TestFunction.toFun f g.val • normOneHilbertSumAction D C Q g x ∂μ := by
  let : Module.Finite ℚ A := D.finite_rat
  let ψ : G₁ → H := fun g => f.toFun (g : G) • normOneHilbertSumAction D C Q g x
  have hψ : Integrable ψ μ := by
    have hcont : Continuous fun g : G₁ => normOneHilbertSumAction D C Q g x := by
      apply (PiLp.continuousLinearEquiv 2 ℂ SumFiber).symm.continuous.comp
      exact continuous_pi fun i =>
        (Q i).continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
    exact ((normOneTestFunction f).continuous.smul hcont).integrable_of_hasCompactSupport
      (hasCompactSupport_normOneTestFunction f).smul_right
  ext i
  change (Q i).integratedTestFunction μ f (x i) =
    PiLp.proj (𝕜 := ℂ) 2 SumFiber i (∫ g, ψ g ∂μ)
  rw [← (PiLp.proj (𝕜 := ℂ) 2 SumFiber i).integral_comp_comm hψ]
  rfl

private theorem operatorTrace_hilbertSumIntegratedTestFunction (c : Fin m → ℂ)
    (hc : ∀ i, (Q i).HasTrace μ f.toFun (c i)) :
    operatorTrace (hilbertSumIntegratedTestFunction D C Q μ f) = ∑ i, c i := by
  classical
  let T (i : Fin m) := (Q i).integratedTestFunction μ f
  let S (i : Fin m) : H →L[ℂ] H := (piInclude i ∘L T i) ∘L PiLp.proj 2 SumFiber i
  have hS (i : Fin m) : IsTraceClass (S i) ∧ operatorTrace (S i) = c i := by
    have ht := (hasTrace_iff_integratedTestFunction D C (Q i) μ f (c i)).mp (hc i)
    let ι := piInclude (Fib := SumFiber) i
    let p := PiLp.proj (𝕜 := ℂ) 2 SumFiber i
    have hp : p ∘L ι = ContinuousLinearMap.id ℂ (Q i).Space := by
      ext y
      change PiLp.single (β := SumFiber) 2 i y i = y
      exact PiLp.single_eq_same (β := SumFiber) 2 i y
    obtain ⟨hs, -, htr⟩ := operatorTraceCyclicity (Q i).Space H (T i) ι p ht.1
    rw [hp, ContinuousLinearMap.comp_id] at htr
    exact ⟨hs, htr.trans ht.2⟩
  have hsum (s : Finset (Fin m)) :
      IsTraceClass (∑ i ∈ s, S i) ∧ operatorTrace (∑ i ∈ s, S i) = ∑ i ∈ s, c i := by
    induction s using Finset.induction_on with
    | empty => simpa [operatorTrace_zero] using (isTraceClass_zero (E := H))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ⟨isTraceClass_add _ _ (hS i).1 ih.1,
        (operatorTrace_add _ _ (hS i).1 ih.1).trans (congrArg₂ (· + ·) (hS i).2 ih.2)⟩
  have hB : hilbertSumIntegratedTestFunction D C Q μ f = ∑ i, S i := by
    rw [hilbertSumIntegratedTestFunction, piAssemble_eq_sum]
    simp only [S, T, ContinuousLinearMap.comp_assoc]
  rw [hB]
  exact (hsum Finset.univ).2

end HilbertSum

section CompactPicture

attribute [local instance] AlgebraInvolution.points_t2Space

variable [Module.Finite ℚ A] {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {P : Subgroup (normOne D.rationalInvolution)} {d : ℕ}

local notation "Kc" => harrisNormOneCompact D C
local notation "compactKc" => isCompact_harrisNormOneCompact D C

variable {π : ContRepresentation ℂ P V}
  {τ : ContRepresentation ℂ (P ⊓ harrisNormOneCompact D C :
    Subgroup (normOne D.rationalInvolution)) V}
variable (hτ : ∀ k : (P ⊓ harrisNormOneCompact D C : Subgroup (normOne D.rationalInvolution)),
  τ k = π (Subgroup.inclusion inf_le_left k))
variable (hPK : Function.Surjective fun a : P × harrisNormOneCompact D C =>
  (a.1 : normOne D.rationalInvolution) * (a.2 : normOne D.rationalInvolution))
variable (logP : P →ₜ* Multiplicative (Fin d → ℝ))
variable (hlog : ∀ k : (P ⊓ harrisNormOneCompact D C : Subgroup (normOne D.rationalInvolution)),
  logP (Subgroup.inclusion inf_le_left k) = 1)
variable (hP : IsClosed (P : Set (normOne D.rationalInvolution)))
variable (hπ : Continuous fun x : P × V => π x.1 x.2)
variable {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
variable (μ : Measure (normOne D.rationalInvolution)) [IsHaarMeasure μ]
variable (f : TestFunction D.rationalInvolution χ) (hf : IsLeftCompactFinite D C f.toFun)

local notation "compactActionAt" => coinducedExponentialTwistCompact hτ hPK logP hlog hP compactKc hπ

include hτ hPK logP hlog hP hπ μ f hf in
/-- The compact-picture trace of a left-finite Harris test function. -/
def harrisCompactInducedTrace : (Fin d → ℂ) → ℂ := by
  letI : CompactSpace Kc := isCompact_iff_compactSpace.mp compactKc
  letI := finiteDimensional_compactLeftTranslateSpan_normOneTestFunction D C f hf
  exact coinducedExponentialTwistTrace (normOneTestFunction f)
    hτ hPK logP hlog hP hπ μ (hasCompactSupport_normOneTestFunction f)

theorem differentiable_harrisCompactInducedTrace :
    Differentiable ℂ (harrisCompactInducedTrace D C hτ hPK logP hlog hP hπ μ f hf) := by
  let : CompactSpace Kc := isCompact_iff_compactSpace.mp compactKc
  let : FiniteDimensional ℂ (compactLeftTranslateSpan Kc (normOneTestFunction f)) :=
    finiteDimensional_compactLeftTranslateSpan_normOneTestFunction D C f hf
  exact differentiable_coinducedExponentialTwistTrace (normOneTestFunction f)
    hτ hPK logP hlog hP hπ μ (hasCompactSupport_normOneTestFunction f)

/-- The trace in a compact picture agrees with the sum of constituent traces
in any dense equivariant Hilbert realization as a finite sum. -/
theorem harrisCompactInducedTrace_eq_sum (z : Fin d → ℂ) {m : ℕ}
    (Q : Fin m → RealRepresentation.{u,v,w,h} D C)
    (J : τ.coindV (subgroupInclusionHom inf_le_right) →L[ℂ] PiLp 2 (fun i => (Q i).Space))
    (hJ : Function.Injective J) (hdense : DenseRange J)
    (hact : ∀ g s, J (compactActionAt z g s) = normOneHilbertSumAction D C Q g (J s))
    (c : Fin m → ℂ) (hc : ∀ i, (Q i).HasTrace μ f.toFun (c i)) :
    harrisCompactInducedTrace D C hτ hPK logP hlog hP hπ μ f hf z = ∑ i, c i := by
  let : CompactSpace Kc := isCompact_iff_compactSpace.mp compactKc
  let : FiniteDimensional ℂ (compactLeftTranslateSpan Kc (normOneTestFunction f)) :=
    finiteDimensional_compactLeftTranslateSpan_normOneTestFunction D C f hf
  have hcompare := isTraceClass_and_operatorTrace_eq_coinducedExponentialTwistTrace
    hτ hPK logP hlog hP hπ μ (normOneTestFunction f) (hasCompactSupport_normOneTestFunction f)
    z (normOneHilbertSumAction D C Q) J hJ hdense hact
    (hilbertSumIntegratedTestFunction D C Q μ f) (hilbertSumIntegratedTestFunction_apply D C Q μ f)
  exact hcompare.2.symm.trans (operatorTrace_hilbertSumIntegratedTestFunction D C Q μ f c hc)

/-- A compact-picture model with tempered Hilbert-sum realizations on the
imaginary axis gives a basic trace family. -/
def BasicTraceFamily.ofCompactRealization (hd : 0 < d) (length : (Fin d → ℝ) → ℕ)
    (Q : (t : Fin d → ℝ) → Fin (length t) → RealRepresentation.{u,v,w,h} D C)
    (hQ : ∀ t i, (Q t i).IsTempered μ)
    (hχ : ∀ t i, HasCentralCharacter σ (Q t i).linearAction χ⁻¹)
    (J : (t : Fin d → ℝ) → τ.coindV (subgroupInclusionHom inf_le_right) →L[ℂ]
      PiLp 2 (fun i => (Q t i).Space))
    (hJ : ∀ t, Function.Injective (J t)) (hdense : ∀ t, DenseRange (J t))
    (hact : ∀ t g s, J t (compactActionAt (fun i => (t i : ℂ) * Complex.I) g s) =
      normOneHilbertSumAction D C (Q t) g (J t s)) :
    BasicTraceFamily.{u,v,w,h} D C χ μ := by
  classical
  refine
    { dim := d
      dim_pos := hd
      length := length
      constituent := Q
      isTempered_constituent := hQ
      hasCentralCharacter_constituent := hχ
      trace := fun f z => if hf : IsLeftCompactFinite D C f.toFun then
        harrisCompactInducedTrace D C hτ hPK logP hlog hP hπ μ f hf z else 0
      differentiable_trace := ?_
      trace_imaginary := ?_ }
  · intro f hf
    simpa only [dite_eq_left hf] using differentiable_harrisCompactInducedTrace D C hτ hPK logP
      hlog hP hπ μ f hf
  · intro f hf t c hc
    simpa only [dite_eq_left hf] using harrisCompactInducedTrace_eq_sum D C hτ hPK logP hlog hP hπ
      μ f hf _ (Q t) (J t) (hJ t) (hdense t) (hact t) c hc

end CompactPicture

end Langlands.Shimura.KottwitzReal
