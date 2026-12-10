import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientDecayReductionStatement
import Langlands.Representation.RealReductive.DiscreteSeriesInfinitesimalCharacterReductionProof
import Langlands.Representation.RealReductive.InfinitesimalCharacterCenterFinite

/-!
# Proof of the reduction of the decay of discrete series coefficients

Let `π` be an irreducible discrete series with continuous scalar `A_G`-action. The existence
statement for the discrete series gives a Harish-Chandra module `(ρ, dπ)` of `π` with an
infinitesimal character. The representation is admissible, so its `K`-finite vectors are
smooth and lie in the Harish-Chandra space; under the infinitesimal character, `Z(𝔤_ℂ)` acts on
each of them by scalars. Unitarity on `⁰G ⊇ K` and the square integrability of the `K`-finite
coefficients then supply every hypothesis of the Schwartz estimate for square-integrable
`K`-finite, `Z(𝔤_ℂ)`-finite coefficients.
-/

noncomputable section

open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- The existence statement for the discrete series and the Schwartz estimate for
square-integrable `K`-finite, `Z(𝔤_ℂ)`-finite coefficients imply the decay of the `K`-finite
coefficients of every irreducible discrete series with continuous scalar `A_G`-action. -/
theorem discreteSeriesCoefficientDecayReduction :
    DiscreteSeriesCoefficientDecayReductionStatement.{u, v, w} R := by
  intro hExist hDecay hR d μ hμ π χ hirr hds hχ hscal x hx y hy r hr
  obtain ⟨-, hmod⟩ := hExist hR μ hμ
  obtain ⟨ρ, dπ, hHC, hinf⟩ := hmod π ⟨hirr, hds, χ, hχ, hscal⟩
  have hadm : IsAdmissibleLC π.toFrechet.action R.maximalCompact :=
    isAdmissibleLC_of_isUnitaryOnZeroGroup R hR π hirr hds.1 χ hscal
  have hyHC : y ∈ harishChandraSpace R π.toFrechet :=
    ⟨hy, kFiniteVectors_le_smoothVectorsFrechet R π.toFrechet hadm hy⟩
  have hK (k : R.maximalCompact) (v w : π.Space) :
      ⟪π.action (k : G) v, π.action (k : G) w⟫_ℂ = ⟪v, w⟫_ℂ :=
    hds.1 ⟨k, R.maximalCompact_le_zeroGroup k.2⟩ v w
  exact hDecay hR d μ hμ π hK dπ hHC.2.1 x hx y hyHC
    (isEnvelopingCenterFinite_of_hasInfinitesimalCharacter R dπ hinf _) (hds.2 x hx y hy) r hr

end Langlands.RealReductive
