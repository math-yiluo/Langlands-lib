import Langlands.Ngo.LinearSpringer.NormalizationColengthOfSpectral
import Langlands.Ngo.LinearSpringer.UnitsLieColengthStatement

/-! # The Lie algebra colength of `B^× → (B♭)^×` over the disc, from the spectral statements

`UnitsLieColengthStatement` is deduced from the statements on the spectral order
(`SpectralOrderStatement`) and on its normalization (`SpectralNormalizationStatement`). -/

universe u

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Ngo.LinearSpringer

open Langlands.GroupScheme

/-- The cokernel of `Lie J → Lie J♭` is `B♭/B`, whose length over `k[[t]]` is `δ`
by the colength calculation for the spectral order. -/
theorem unitsLieColength_of_spectral (hO : SpectralOrderStatement.{u})
    (hN : SpectralNormalizationStatement.{u}) : UnitsLieColengthStatement.{u} := by
  intro k _ P hP hd hs
  obtain ⟨_, _, hrank, -⟩ := hN P hP hd hs
  refine ⟨⟨Module.finBasisOfFinrankEq _ _ hrank⟩, fun {n m} b b' => ?_⟩
  obtain ⟨hQ, hδ⟩ := normalizationColength_of_spectral hO hN P hP hd hs
  have hl : Module.length (PowerSeries k)
      (Additive (lieKernel (FiniteFreeAlgebraUnits.groupScheme b') (PowerSeries k)) ⧸
        LinearMap.range (Lie.targetMapLinear
          (FiniteFreeAlgebraUnits.map b b' (orderToNormalization P hP)) (PowerSeries k))) =
      Module.length (PowerSeries k) (normalizationQuotient P hP) :=
    (FiniteFreeAlgebraUnits.lieCokernelEquiv b b' (orderToNormalization P hP)).length_eq
  refine ⟨?_, hl.trans hδ⟩
  rw [← Module.length_ne_top_iff, hl]
  exact Module.length_ne_top_iff.2 hQ

end Langlands.Ngo.LinearSpringer
