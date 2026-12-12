import Langlands.Analysis.ConvolutionIntegral
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Irreducible

/-! # Convolution of compact character projectors -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- The dimension times the conjugate of the character of a matrix representation. -/
def compactCharacterKernel {K : Type*} [Group K] {d : ℕ}
    (ρ : _root_.Representation ℂ K (Fin d → ℂ)) (x : K) : ℂ :=
  (d : ℂ) * star (LinearMap.trace ℂ (Fin d → ℂ) (ρ x))

/-- Character projectors for Haar probability are idempotent, and projectors
for inequivalent irreducible representations have zero convolution. -/
def CompactCharacterProjectorConvolution (K : Type*) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] : Prop :=
  ∀ (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant],
    (∀ (d : ℕ) (ρ : _root_.Representation ℂ K (Fin d → ℂ)),
      Continuous (fun p : K × (Fin d → ℂ) => ρ p.1 p.2) →
      ρ.IsIrreducible →
      Hecke.convolutionIntegral ν (compactCharacterKernel ρ) (compactCharacterKernel ρ) =
        compactCharacterKernel ρ) ∧
    ∀ (d e : ℕ) (ρ : _root_.Representation ℂ K (Fin d → ℂ))
      (τ : _root_.Representation ℂ K (Fin e → ℂ)),
      Continuous (fun p : K × (Fin d → ℂ) => ρ p.1 p.2) →
      Continuous (fun p : K × (Fin e → ℂ) => τ p.1 p.2) →
      ρ.IsIrreducible → τ.IsIrreducible → IsEmpty (τ.Equiv ρ) →
      Hecke.convolutionIntegral ν (compactCharacterKernel ρ) (compactCharacterKernel τ) = 0

end Langlands.BaseChange.Unitary
