import Langlands.Shimura.PEL.HarrisIntegralTraceExtensionInputs
import Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction
import Langlands.Shimura.PEL.HarrisKottwitzFiniteTrace
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Reduction of the Harris basic trace expansion to scalar actions and trace identities -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Analysis.OperatorIdeals
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "𝔤" => D.complexLieAlgebra
local notation "Z𝔤" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤)

/-- Coefficient-independent data for the expansion of a non-tempered trace. The isolated
terms have the same scalar actions of the enveloping centre as the original representation.
For each proper family, one central element detects the imaginary parameter through a
nonconstant polynomial in a single coordinate that determines the parameter. -/
def HarrisBasicTraceExpansionDataStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁) [IsHaarMeasure μ],
  ∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
    ¬ P.IsTempered μ →
    ∃ (m : ℕ) (Q : Fin m → RealRepresentation.{u,v,w,h} D C) (a : Fin m → ℤ)
      (l : ℕ) (B : Fin l → BasicTraceFamily.{u,v,w,h} D C χ μ)
      (ν : (j : Fin l) → Fin (B j).dim → ℂ) (b : Fin l → ℤ),
      (∀ i, (Q i).IsTempered μ ∧ HasCentralCharacter σ (Q i).linearAction χ⁻¹ ∧
        ∀ (z : Z𝔤) (c : ℂ),
          UniversalEnvelopingAlgebra.lift ℂ (Q i).lie z = c • 1 ↔
            UniversalEnvelopingAlgebra.lift ℂ P.lie z = c • 1) ∧
      (∀ j, ∃ (z : Z𝔤) (i : Fin (B j).dim) (p : Polynomial ℂ),
        Function.Injective (fun t : Fin (B j).dim → ℝ => (t i : ℂ)) ∧ 0 < p.natDegree ∧
        ∀ t (k : Fin ((B j).length t)) (c : ℂ),
          UniversalEnvelopingAlgebra.lift ℂ ((B j).constituent t k).lie z = c • 1 →
            p.eval (t i : ℂ) = c) ∧
      ∀ f : TestFunction σ χ, IsLeftCompactFinite D C f.toFun →
        operatorTrace (P.integratedTestFunction μ f) =
          ∑ i, (a i : ℂ) * operatorTrace ((Q i).integratedTestFunction μ f) +
            ∑ j, (b j : ℂ) * (B j).trace f (ν j)

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

private theorem finite_dualCharacter_parameters
    (hρ : IsIrreducibleCoefficient D ρ)
    {χ : Subgroup.center G →* ℂˣ} {μ : Measure G₁}
    (B : BasicTraceFamily.{u,v,w,h} D C χ μ)
    (z : Z𝔤) (i : Fin B.dim) (p : Polynomial ℂ)
    (hi : Function.Injective (fun t : Fin B.dim → ℝ => (t i : ℂ)))
    (hp : 0 < p.natDegree)
    (hscalar : ∀ t (k : Fin (B.length t)) (c : ℂ),
      UniversalEnvelopingAlgebra.lift ℂ (B.constituent t k).lie z = c • 1 →
        p.eval (t i : ℂ) = c) :
    {t : Fin B.dim → ℝ | ∃ k, HasDualInfinitesimalCharacter D C ρ (B.constituent t k)}.Finite := by
  classical
  let S := {t : Fin B.dim → ℝ | ∃ k, HasDualInfinitesimalCharacter D C ρ (B.constituent t k)}
  by_cases hS : S.Nonempty
  · obtain ⟨t₀, k₀, hk₀⟩ := hS
    obtain ⟨c₀, hc₀, _⟩ := hk₀ z
    let roots := (p - Polynomial.C c₀).roots
    refine (Set.Finite.preimage (f := fun t : Fin B.dim → ℝ => (t i : ℂ))
      hi.injOn roots.finite_toSet).subset ?_
    rintro t ⟨k, hk⟩
    obtain ⟨c, hc, hkz⟩ := hk z
    let : Nontrivial (ℂ ⊗[L] W) := nontrivial_of_isIrreducibleCoefficient D ρ hρ
    have he : c • (1 : Module.End ℂ (Module.Dual ℂ (ℂ ⊗[L] W))) = c₀ • 1 :=
      hc.symm.trans hc₀
    have hone : (1 : Module.End ℂ (Module.Dual ℂ (ℂ ⊗[L] W))) ≠ 0 := one_ne_zero
    have hc' : c = c₀ := smul_left_injective ℂ hone he
    exact (Polynomial.mem_roots_sub_C (Polynomial.natDegree_pos_iff_degree_pos.mp hp)).2
      ((hscalar t k c hkz).trans hc')
  · change S.Finite
    rw [Set.not_nonempty_iff_eq_empty.mp hS]
    exact Set.finite_empty

/-- Scalar-action data and an identity of integrated operator traces imply the basic trace
expansion for any finite-dimensional irreducible coefficient. -/
def HarrisBasicTraceExpansionReductionStatement [FiniteDimensional L W] : Prop :=
  HarrisBasicTraceExpansionDataStatement.{u,v,w,h} D C →
    HarrisBasicTraceExpansionStatement.{u,v,w,a,h} D C ρ

theorem harrisBasicTraceExpansionReduction [FiniteDimensional L W] :
    HarrisBasicTraceExpansionReductionStatement.{u,v,w,a,h} D C ρ := by
  classical
  intro hData hρ χ μ hμ P hχ
  let : IsHaarMeasure μ := hμ
  by_cases hP : P.IsTempered μ
  · refine ⟨1, fun _ => P, fun _ => 1, 0, Fin.elim0, fun j => Fin.elim0 j, Fin.elim0,
      fun _ => ⟨hP, hχ, Iff.rfl⟩, fun j => Fin.elim0 j, ?_⟩
    intro f _ c hc
    simpa using hc (0 : Fin 1)
  obtain ⟨m, Q, a, l, B, ν, b, hQ, hB, hTrace⟩ := hData χ μ P hχ hP
  refine ⟨m, Q, a, l, B, ν, b, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨htemp, hcentral, hscalar⟩ := hQ i
    refine ⟨htemp, hcentral, ?_⟩
    constructor
    · intro h z
      obtain ⟨c, hc, hcz⟩ := h z
      exact ⟨c, hc, (hscalar z c).mp hcz⟩
    · intro h z
      obtain ⟨c, hc, hcz⟩ := h z
      exact ⟨c, hc, (hscalar z c).mpr hcz⟩
  · intro j
    obtain ⟨z, i, p, hi, hp, hscalar⟩ := hB j
    exact finite_dualCharacter_parameters D C ρ hρ (B j) z i p hi hp hscalar
  · intro f hf c hc
    have hQtrace (i : Fin m) : operatorTrace ((Q i).integratedTestFunction μ f) = c i :=
      ((hasTrace_iff_integratedTestFunction D C (Q i) μ f (c i)).mp (hc i)).2
    apply (hasTrace_iff_integratedTestFunction D C P μ f _).mpr
    refine ⟨isTraceClass_integratedTestFunction_of_isFiniteVector D C f P μ hχ hf, ?_⟩
    simpa only [hQtrace] using hTrace f hf

end Langlands.Shimura.KottwitzReal
