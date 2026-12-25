import Langlands.Endoscopy.SimultaneousTransfer.LocalImage
import Langlands.Endoscopy.SimultaneousTransfer.LocalRowComparison
import Langlands.Endoscopy.SimultaneousTransfer.ComparisonFromRows
import Langlands.Endoscopy.SimultaneousTransfer.CuspidalGluing
import Langlands.Endoscopy.SimultaneousTransfer.FilteredCuspidal

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u w z

/-- The cuspidal image of the product of the individual transfers: the row
comparison of the local family gives an extended comparison map, local
comparison with stable determination gives the inclusion of the fixed stable
cuspidal families in the image, and the comparison gives the other inclusion. -/
theorem localCuspidal : LocalCuspidalStatement.{u,w,z} := by
  intro F _ _ _ _ _ laws Z compat A low top D m Ω _ π germs
  have hT := Z.transfers laws.toDescentLaws top
  let L := Z.layers laws.toDescentLaws A low
  obtain ⟨U, hc, _⟩ := comparisonFromRows D L m (Z.covers _)
    (localRowComparison laws Z compat A low) _ hT
  exact filteredCuspidal D L _ U hc (cuspidalGluing D m π germs (Z.determination _) _ hT)

end Langlands.Endoscopy.SimultaneousTransfer
