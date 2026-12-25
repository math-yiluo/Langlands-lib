import Langlands.Endoscopy.SimultaneousTransfer.LocalImage
import Langlands.Endoscopy.SimultaneousTransfer.LocalRowComparison
import Langlands.Endoscopy.SimultaneousTransfer.ComparisonFromRows
import Langlands.Endoscopy.SimultaneousTransfer.CuspidalGluing
import Langlands.Endoscopy.SimultaneousTransfer.FilteredImage
import Langlands.Endoscopy.SimultaneousTransfer.SimultaneousEquiv

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u w z

/-- Extend the product of the individual transfers by the row comparisons,
lift the stable cuspidal families by gluing, obtain the projected image by
lifting successive leading terms, and recover the extended image from the
projected one. -/
theorem localRange : LocalRangeStatement.{u,w,z} := by
  intro F _ _ _ _ _ laws Z compat A low top D L m T grade leading lifting Ω _ π germs
  have hT := Z.transfers laws.toDescentLaws top
  obtain ⟨U, hc, _⟩ := comparisonFromRows D L m (Z.covers _)
    (localRowComparison laws Z compat A low) T hT
  have cusp := cuspidalGluing D m π germs (Z.determination _) T hT
  have image := filteredImage D L grade leading lifting T U hc cusp
  exact ⟨U, hc, hc.extended_range (Z.covers _) image, image⟩

end Langlands.Endoscopy.SimultaneousTransfer
