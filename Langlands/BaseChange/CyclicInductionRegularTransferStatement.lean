import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.HarmonicAnalysis.Basic
import Langlands.ClassFieldTheory.Local.Norms
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Statement: transfer of regularly supported functions for cyclic automorphic induction

Henniart–Herb, *Automorphic induction for `GL(n)` (over local nonarchimedean fields)* (1995),
Theorem 3.8 (printed p. 142), for a nonarchimedean local field `F` of characteristic zero. Let
`E/F` be a cyclic extension of degree `d` with generator `σ₀`, `κ` a character of `F^×` whose
kernel is the norm group of `E`, `b` an `F`-basis of `E`, `e₀ ≠ 0` in `E` with
`σ₀ e₀ = (−1)^{m(d−1)} e₀`, and `μG`, `μH` Haar measures on `G = GL_{md}(F)` and `H = GL_m(E)`.

1. Every Schwartz–Bruhat function `φ` on `G` supported in the regular semisimple set has a
   matching (`AreKappaMatching`) Schwartz–Bruhat function `f` on `H` supported in the elements
   of `H` that are regular semisimple in `G`.
2. Conversely, every Schwartz–Bruhat function `f` on `H` supported in the elements regular
   semisimple in `G` and satisfying `IsKappaTransferCompatible` has a matching Schwartz–Bruhat
   function `φ` on `G` supported in the regular semisimple set.

This is a statement only. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory
open Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis
open Langlands.JacquetLanglands

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

/-- Henniart–Herb, Theorem 3.8 (i) and (ii): transfer between Schwartz–Bruhat functions on
`GL_{md}(F)` supported in the regular semisimple set and Schwartz–Bruhat functions on
`GL_m(E)` supported in the elements regular semisimple in `GL_{md}(F)`, for `F` of
characteristic zero. -/
def CyclicInductionRegularTransferStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] (σ₀ : E ≃ₐ[F] E) (d m : ℕ),
    IsCyclicAlgebra σ₀ d →
    ∀ (κ : Fˣ →* Circle), κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
      [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
      (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure],
      (∀ φ : SchwartzBruhat (GeneralLinear (m * d) F), IsRegularSupported φ →
        ∃ f : SchwartzBruhat (GeneralLinear m E),
          (∀ h : GeneralLinear m E, f h ≠ 0 →
            IsRegularSemisimple (restrictionEmbedding b m h)) ∧
          AreKappaMatching b κ σ₀ e₀ μG μH φ f) ∧
      (∀ f : SchwartzBruhat (GeneralLinear m E),
        (∀ h : GeneralLinear m E, f h ≠ 0 →
          IsRegularSemisimple (restrictionEmbedding b m h)) →
        IsKappaTransferCompatible b κ σ₀ e₀ μH f →
        ∃ φ : SchwartzBruhat (GeneralLinear (m * d) F),
          IsRegularSupported φ ∧ AreKappaMatching b κ σ₀ e₀ μG μH φ f)

end Langlands.BaseChange
