import Langlands.Representation.RealReductive.CartanOrbitalMeasureTransport
import Langlands.Representation.RealReductive.CartanSubgroupRankOneProof
import Langlands.Representation.RealReductive.CartanFourierCoefficientRankOneStatement
import Langlands.Representation.RealReductive.TemperedOrbitalSeparationRankOneStatement

/-! # Tempered orbital separation in split rank at most one -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure
open scoped Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- In split rank at most one, the rank-one Cartan coefficient formula and
smooth invariant integral extension imply tempered orbital separation. -/
theorem temperedOrbitalSeparationRankOne_of_smoothCartanExtensions
    (hext : R.IsConnectedRealPoints → R.HasSplitRankAtMostOne →
      ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
        (f : R.zeroGroup → ℂ), R.schwartzSpace d f → HasSmoothCartanExtensions (R := R) μ f)
    (hcoeff : CartanFourierCoefficientRankOneStatement.{u, v, w} R) :
    TemperedOrbitalSeparationRankOneStatement.{u, v, w} R := by
  intro hr hR d μ hμ χ hχ f hf hvanish
  let := hμ
  have hv := cartanOrbitalVanishes_of_fourier (hcoeff hr) hR d μ χ hχ f hf
    (fun τ Θ hi ht hs hΘ => (hvanish τ Θ hi ht (by simpa [HasSplitCharacter] using hs) hΘ).2)
    (hext hR hr d μ f hf) (N := 1) (fun 𝔥 h𝔥 => hr 𝔥 h𝔥.1 h𝔥)
  have hcartan := cartanSubgroupRankOneStatement.{u, v} 𝔸 G R hR hr
  intro γ hreg measures
  obtain ⟨h𝔥, hmem, -, hle, hindex⟩ := hcartan.2.2.1.2.2 γ hreg
  obtain ⟨g, hθ⟩ := hcartan.1.1 _ h𝔥
  exact orbitalIntegralOn_eq_zero_of_fixedCartan hR μ f γ measures h𝔥 hmem hle hindex
    (cartanOrbitalVanishes_of_conj hR μ f g h𝔥 hθ.1 (hv _ hθ)) hreg

end Langlands.RealReductive
