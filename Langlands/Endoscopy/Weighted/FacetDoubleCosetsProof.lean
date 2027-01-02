import Langlands.Endoscopy.Weighted.FacetProjectionProof
import Langlands.Endoscopy.Weighted.FacetCellCoveringProof
import Langlands.Endoscopy.Weighted.FacetPairedRealizationProof
import Langlands.Endoscopy.Weighted.FacetCellOrbitComparisonProof

/-! # Parabolic double cosets with paired graded motions -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u' w

/-- Choose integral realizations of a common family of targets whose cells
partition the rational points over each field. -/
theorem normalizerCells : NormalizerCellsStatement.{i,x,y,r,u,u',w} :=
  normalizerCells_of_covering cellCovering cellCovering pairedRealization cellOrbitComparison

/-- Both partitions use the same grade maps. Levi projection holds at the
original position and at each target position. -/
theorem doubleCosets : DoubleCosetsStatement.{i,x,y,r,u,u',w} := by
  intro D I R R₀ S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t₀ t v₀ v N
    hW hX ht₀ ht₀v₀ ht₀v ht htv₀ htv Y Y' Y₀ Y₀' Z Z₀ U₀ U₀' J J' U U' i i'
  obtain ⟨b, c, n, n', hn, hn', hc, hc'⟩ :=
    normalizerCells hW hX ht₀ ht₀v₀ ht₀v ht htv₀ htv J J' U U' i i'
  exact ⟨projection hW hX ht htv₀ htv J U, projection hW hX ht htv₀ htv J' U', b,
    fun j => (c j).motion Z Z₀, fun j => (c j).representative i (hn j),
    fun j => (c j).representative i' (hn' j),
    And.intro hc (fun j => projection hW hX ht htv₀ (c j).position J _),
    And.intro hc' (fun j => projection hW hX ht htv₀ (c j).position J' _)⟩

end Langlands.Endoscopy.Weighted.Facet
