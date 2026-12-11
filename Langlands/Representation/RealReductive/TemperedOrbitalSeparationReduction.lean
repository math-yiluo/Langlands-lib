import Langlands.Representation.RealReductive.CartanOrbitalMeasureTransport
import Langlands.Representation.RealReductive.CartanSubgroupProof
import Langlands.Representation.RealReductive.TemperedOrbitalSeparationStatement

/-! # Tempered orbital separation from invariant integral extension and Cartan coefficients -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure
open scoped Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Invariant integral extension and the Cartan coefficient formula imply
tempered orbital separation. -/
theorem temperedOrbitalSeparation_of_extension_and_fourier
    (hext : InvariantIntegralExtensionStatement.{u, v})
    (hcoeff : CartanFourierCoefficientStatement.{u, v, w} R) :
    TemperedOrbitalSeparationStatement.{u, v, w} R := by
  intro hR d μ hμ χ hχ f hf hvanish
  let := hμ
  have he : HasSmoothCartanExtensions (R := R) μ f := by
    intro 𝔥 h𝔥 Φ hΦ μH _ _ ν hν hhigher
    obtain ⟨F, hF, hreg, -, -⟩ := hext 𝔸 G R hR 𝔥 h𝔥 Φ hΦ d μ μH ν hν f hf hhigher
    exact ⟨F, hF, hreg⟩
  have hbound (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : R.splitRank 𝔥 ≤ Module.finrank ℝ R.lieAlgebra :=
    (Nat.sub_le _ _).trans (Submodule.finrank_le _)
  have hv := cartanOrbitalVanishes_of_fourier hcoeff hR d μ χ hχ f hf
    (fun τ Θ hi ht hs hΘ => (hvanish τ Θ hi ht (by simpa [HasSplitCharacter] using hs) hΘ).2)
    he (fun 𝔥 _ => hbound 𝔥)
  have hcartan := cartanSubgroupStatement.{u, v} 𝔸 G R hR
  intro γ hreg measures
  obtain ⟨h𝔥, hmem, -, hle, hindex⟩ := hcartan.2.2.1.2.2 γ hreg
  obtain ⟨g, hθ⟩ := hcartan.1.1 _ h𝔥
  exact orbitalIntegralOn_eq_zero_of_fixedCartan hR μ f γ measures h𝔥 hmem hle hindex
    (cartanOrbitalVanishes_of_conj hR μ f g h𝔥 hθ.1 (hv _ hθ)) hreg

end Langlands.RealReductive
