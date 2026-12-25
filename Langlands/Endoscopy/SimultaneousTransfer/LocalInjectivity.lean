import Langlands.Endoscopy.SimultaneousTransfer.LocalImage
import Langlands.Endoscopy.SimultaneousTransfer.LocalRowComparison
import Langlands.Endoscopy.SimultaneousTransfer.ComparisonFromRows
import Langlands.Endoscopy.SimultaneousTransfer.EllipticDetection
import Langlands.Endoscopy.SimultaneousTransfer.FilteredInjectivity

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u w

/-- Detection by the proper Levi pieces and elliptic inversion imply
injectivity of the product of the local transfers. -/
theorem localInjectivity : LocalInjectivityStatement.{u,w} := by
  intro F _ _ _ _ _ laws Z compat A low top D L grade detect inversion
  -- The product of the individual transfers satisfies the row equations.
  have hT := Z.transfers laws.toDescentLaws top
  -- The local row comparisons extend it to all pairs, including the proper ones.
  obtain ⟨U, hc, _⟩ := comparisonFromRows D L _ (Z.covers _)
    (localRowComparison laws Z compat A low) _ hT
  -- Inversion kills the cuspidal kernel; the Levi filtration does the rest.
  exact filteredInjectivity D L (Z.covers _) grade detect _ U hc
    (ellipticDetection D _ inversion _ hT)

end Langlands.Endoscopy.SimultaneousTransfer
