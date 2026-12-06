import Langlands.Representation.Shahidi.PairingMeasure
import Langlands.Representation.Classification.Supercuspidal
import Langlands.Representation.Unitary.PositiveFormTensor

/-! # Normalization of the supercuspidal Whittaker pairing -/

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory Whittaker

universe uF uV

/-- For a smooth irreducible supercuspidal representation with an invariant
positive form, fix a nonzero standard Whittaker functional and Haar measure.
A positive rescaling of the form realizes the matrix-coefficient pairing in
Shahidi's Lemma 1.1. -/
def SupercuspidalWhittakerPairingNormalizationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)
    (n : ℕ) (V : Type uV) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
    (b : InvariantPositiveForm π),
    letI := T.topology
    IsSmooth π → IsSupercuspidal π → π.IsIrreducible →
      ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (ℓ : glFunctionals ψ n π),
        ℓ.val ≠ 0 →
        ∀ [MeasurableSpace (upperUnipotent (n + 1) F.Carrier)]
          [BorelSpace (upperUnipotent (n + 1) F.Carrier)]
          (μ : Measure (upperUnipotent (n + 1) F.Carrier)) [μ.IsHaarMeasure],
          ∃ (a : ℝ) (ha : 0 < a), IsWhittakerPairingNormalized ψ n π (b.rescale a ha) ℓ μ

end Langlands.Shahidi
