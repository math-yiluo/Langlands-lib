import Langlands.Ngo.LinearSpringer.DimensionLengthOfSpectral
import Langlands.Ngo.LinearSpringer.NormalizationColengthStatement

/-! # Serre's δ invariant as a length over the disc, from the spectral statements

`NormalizationColengthStatement` is deduced from the statements on the spectral order
(`SpectralOrderStatement`) and on its normalization (`SpectralNormalizationStatement`). -/

universe u

namespace Langlands.Ngo.LinearSpringer

/-- `B♭/B` has finite length over `k[[t]]`, equal to `δ`, deduced from the statements on the
spectral order and on its normalization. -/
theorem normalizationColength_of_spectral (hO : SpectralOrderStatement.{u})
    (hN : SpectralNormalizationStatement.{u}) : NormalizationColengthStatement.{u} := by
  intro k _ P hP hd hs
  have : Module.Finite (PowerSeries k) (normalization P) := (hN P hP hd hs).1
  obtain ⟨N, hc⟩ := exists_conductor hO hN P hP hd hs
  have hQ := isFiniteLength_normalizationQuotient P hP N hc
    (isFiniteLength_truncatedNormalization P N)
  exact ⟨hQ, length_normalizationQuotient_eq_delta P hP hQ⟩

end Langlands.Ngo.LinearSpringer
