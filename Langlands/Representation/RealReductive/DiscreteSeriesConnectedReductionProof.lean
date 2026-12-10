import Langlands.Representation.RealReductive.CompactCentreDerivedCartanProof
import Langlands.Representation.RealReductive.CompactCentreDerivedSquareIntegrableProof
import Langlands.Representation.RealReductive.DiscreteSeriesConnectedReductionStatement
import Langlands.Representation.RealReductive.DiscreteSeriesIdentityComponentReductionProof
import Langlands.Representation.RealReductive.DiscreteSeriesInfinitesimalCharacterReductionProof
import Langlands.Representation.RealReductive.DiscreteSeriesSliceReductionProof
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.ZeroGroupIdentityComponentCompactCentreProof

/-! # Reduction of the discrete-series criterion to a connected semisimple group -/

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- Compose the norm-one, Hilbert coefficient, identity-component and central-product
reductions and apply the irreducible admissible character theorem. -/
theorem discreteSeriesConnectedReduction :
    DiscreteSeriesConnectedReductionStatement.{u, v, w} R := by
  intro hcentre hproduct hsemisimple hR μ hμ
  let S := R.zeroReductive hR
  let H := Subgroup.connectedComponentOfOne R.zeroGroup
  have htop : S.zeroGroup = ⊤ := zeroReductive_zeroGroup_eq_top_of_split R hR
  obtain ⟨μ₀, _, hmap, hslice⟩ :=
    discreteSeriesSliceReduction.{u, v, w} R hcentre hR μ hμ
  have hopen : IsOpen (S.zeroGroup : Set R.zeroGroup) := by
    rw [htop, Subgroup.coe_top]
    exact isOpen_univ
  have hmeas : MeasurableEmbedding (Subtype.val : S.zeroGroup → R.zeroGroup) :=
    Topology.IsOpenEmbedding.measurableEmbedding
      (f := (Subtype.val : S.zeroGroup → R.zeroGroup)) hopen.isOpenEmbedding_subtypeVal
  have hcomap : μ.comap (Subtype.val : S.zeroGroup → R.zeroGroup) = μ₀ := by
    rw [← hmap]
    exact hmeas.comap_map μ₀
  have hhilbert := discreteSeriesHilbertCoefficients.{u, v, w} S inferInstance htop μ hμ
  obtain ⟨hν, hiff⟩ := discreteSeriesIdentityComponentReduction.{u, v, w} S μ hμ
  have hH : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨P, hCartan⟩ :=
    hproduct hR hH (zeroGroupIdentityComponentCompactCentre R hR)
  obtain ⟨νD, hνD, hcoeff⟩ :=
    compactCentreDerivedSquareIntegrable.{u, v, w} (R := S.identityComponent)
      ⟨P⟩ _ hν
  have hcriterion := hsemisimple P.derivedGroup P.derived_connected P.derived_semisimple
    P.derived_finite_center νD hνD
  have hfull := hiff.mpr (hcoeff.trans (hcriterion.trans (P.hasCompactCartan_iff hCartan).symm))
  rw [← hcomap] at hslice
  exact ⟨hslice.trans ((exists_congr fun σ => and_congr_right (hhilbert σ)).trans hfull),
    discreteSeriesInfinitesimalCharacterReduction R irreducibleAdmissibleCharacters hR μ hμ⟩

end Langlands.RealReductive
