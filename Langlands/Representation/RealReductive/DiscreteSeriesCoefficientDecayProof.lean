import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientDecayStatement
import Langlands.Representation.RealReductive.DiscreteSeriesInfinitesimalCharacterReductionProof
import Langlands.Representation.RealReductive.InfinitesimalCharacterCenterFinite
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.SquareIntegrableCoefficientDecayProof

/-! # Harish-Chandra decay of discrete series coefficients -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- The order-zero Schwartz bounds for discrete series coefficients follow from admissibility,
the infinitesimal character and square integrability on the zero group. -/
theorem discreteSeriesCoefficientDecay
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] :
    DiscreteSeriesCoefficientDecayStatement.{u, v, w} R := by
  intro hR d μ hμ π χ hirr hds hχ hscalar x hx y hy r hr
  obtain ⟨_, dπ, hmod, hcentral⟩ := discreteSeriesInfinitesimalCharacterReduction R
    irreducibleAdmissibleCharacters hR μ hμ π ⟨hirr, hds, χ, hχ, hscalar⟩
  have hadm := isAdmissibleLC_of_isUnitaryOnZeroGroup R hR π hirr hds.1 χ hscalar
  have hyHC : y ∈ harishChandraSpace R π.toFrechet :=
    ⟨hy, kFiniteVectors_le_smoothVectorsFrechet R π.toFrechet hadm hy⟩
  exact squareIntegrableCoefficientDecay R hR d μ hμ π
    (fun k a b => hds.1 ⟨k, R.maximalCompact_le_zeroGroup k.2⟩ a b)
    dπ hmod.2.1 x hx y hyHC (isEnvelopingCenterFinite_of_hasInfinitesimalCharacter R dπ hcentral _)
    (hds.2 x hx y hy) r hr

end Langlands.RealReductive
