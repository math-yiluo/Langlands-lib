import Langlands.Shimura.PEL.HarrisBasicTraceTestRestriction
import Langlands.Shimura.PEL.HarrisEulerPoincareTemperedExtensionReduction

/-! # The common basic trace expansion for the Harris similitude group -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Analysis.OperatorIdeals
open Langlands.FiniteVectors Langlands.FunctionAction
open Langlands.Shimura.ClozelRealPlace (IsBiFinite)

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K∞" => D.archimedeanCentralizer C
local notation "Z𝔤" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra)

/-- The common basic trace expansion, a Harris-specific premise that combines the clauses of
`HarrisBiFiniteBasicTraceExpansionDataStatement` and `HarrisCompactBasicTraceExpansionStatement`
with one choice of witnesses. Every non-tempered `P` with central character `χ⁻¹` has one
expansion in tempered representations `Q i` and basic trace families `B j` at points `ν j`,
with integral coefficients `a i` and `b j`. The tempered terms share the scalar actions of the
enveloping centre with `P`. Each family comes with a central element, an injective coordinate
of the imaginary parameter and a nonconstant polynomial: whenever the element acts on a
constituent by a scalar, that scalar is the polynomial at the coordinate. The constituents of
each family have, at every imaginary parameter, the same sum of restricted `K_∞`-actions as at
zero. The same integers give a virtual relation of restricted `K_∞`-actions, with each family
represented by its constituents at zero, and the trace identity on every left `K_∞`-finite
test. -/
def HarrisCommonBasicTraceExpansionStatement : Prop :=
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
      (∀ j t, HarrisCompactFamilyEquivalent D C ((B j).constituent t) ((B j).constituent 0)) ∧
      HarrisCompactVirtualZero D C
        (Sum.elim (fun _ : Unit => P) (Sum.elim Q
          (fun x : Σ j, Fin ((B j).length 0) => (B x.1).constituent 0 x.2)))
        (Sum.elim (fun _ => 1) (Sum.elim (fun i => -a i) (fun x => -b x.1))) ∧
      ∀ f : TestFunction σ χ, IsLeftCompactFinite D C f.toFun →
        ∀ c : Fin m → ℂ, (∀ i, (Q i).HasTrace μ f.toFun (c i)) →
          P.HasTrace μ f.toFun
            (∑ i, (a i : ℂ) * c i + ∑ j, (b j : ℂ) * (B j).trace f (ν j))

/-- The common statement gives the compact basic trace expansion. -/
theorem harrisCompactBasicTraceExpansion_of_common
    (h : HarrisCommonBasicTraceExpansionStatement.{u,v,w,h} D C) :
    HarrisCompactBasicTraceExpansionStatement.{u,v,w,h} D C := by
  intro χ μ hμ P hχ hP
  let : IsHaarMeasure μ := hμ
  obtain ⟨m, Q, a, l, B, ν, b, hQ, -, hfam, hvirt, htrace⟩ := h χ μ P hχ hP
  exact ⟨m, Q, a, l, B, ν, b, fun i => ⟨(hQ i).1, (hQ i).2.1⟩, hfam, hvirt, htrace⟩

/-- The common statement gives the expansion data with the identity of integrated operator
traces on every left-finite test. -/
theorem harrisBasicTraceExpansionData_of_common
    (h : HarrisCommonBasicTraceExpansionStatement.{u,v,w,h} D C) :
    HarrisBasicTraceExpansionDataStatement.{u,v,w,h} D C := by
  intro χ μ _ P hχ hP
  obtain ⟨m, Q, a, l, B, ν, b, hQ, hB, -, -, htrace⟩ := h χ μ P hχ hP
  refine ⟨m, Q, a, l, B, ν, b, hQ, hB, fun f hf => ?_⟩
  have hc (i : Fin m) :
      (Q i).HasTrace μ f.toFun (operatorTrace ((Q i).integratedTestFunction μ f)) :=
    (hasTrace_iff_integratedTestFunction D C (Q i) μ f _).mpr
      ⟨isTraceClass_integratedTestFunction_of_isFiniteVector D C f (Q i) μ (hQ i).2.1 hf, rfl⟩
  exact ((hasTrace_iff_integratedTestFunction D C P μ f _).mp (htrace f hf _ hc)).2

private theorem isLeftCompactFinite_of_isBiFinite' {f : G → ℂ}
    (hf : IsBiFinite K∞ f) : IsLeftCompactFinite D C f := by
  let S := Submodule.span ℂ (Set.range fun k : K∞ × K∞ => fun g : G => f (k.1.val * g * k.2.val))
  let : FiniteDimensional ℂ S := hf
  change FiniteDimensional ℂ (orbitSpan (functionRepresentation K∞ G) f)
  refine Submodule.finiteDimensional_of_le (S₂ := S) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  exact Submodule.subset_span ⟨(k⁻¹, 1), by ext g; simp [Subgroup.smul_def]⟩

/-- The common statement gives the expansion data on centrally covariant bi-finite tests. -/
theorem harrisBiFiniteBasicTraceExpansionData_of_common
    (h : HarrisCommonBasicTraceExpansionStatement.{u,v,w,h} D C) :
    HarrisBiFiniteBasicTraceExpansionDataStatement.{u,v,w,h} D C := by
  intro χ μ _ P hχ hP
  obtain ⟨m, Q, a, l, B, ν, b, hQ, hB, htrace⟩ :=
    harrisBasicTraceExpansionData_of_common D C h χ μ P hχ hP
  exact ⟨m, Q, a, l, B, ν, b, hQ, hB,
    fun f _ hbi => htrace f (isLeftCompactFinite_of_isBiFinite' D C hbi)⟩

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The common statement gives the basic trace expansion for every finite-dimensional
irreducible coefficient. -/
theorem harrisBasicTraceExpansion_of_common [FiniteDimensional L W]
    (h : HarrisCommonBasicTraceExpansionStatement.{u,v,w,h} D C) :
    HarrisBasicTraceExpansionStatement.{u,v,w,a,h} D C ρ :=
  harrisBasicTraceExpansionReduction D C ρ (harrisBasicTraceExpansionData_of_common D C h)

/-- The common statement implies `HarrisEulerPoincareTemperedExtensionStatement`. That
statement keeps its own hypotheses: an irreducible finite-dimensional coefficient with central
character `χ`, and a left `K_∞`-finite test whose trace on every tempered representation with
central character `χ⁻¹` is the Euler–Poincaré characteristic. -/
theorem harrisEulerPoincareTemperedExtension_of_common [FiniteDimensional L W]
    (h : HarrisCommonBasicTraceExpansionStatement.{u,v,w,h} D C) :
    HarrisEulerPoincareTemperedExtensionStatement.{u,v,w,a,h} D C ρ :=
  harrisEulerPoincareTemperedExtensionReduction D C ρ
    (harrisCompactBasicTraceExpansion_of_common D C h)

end Langlands.Shimura.KottwitzReal
