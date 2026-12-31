import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalBorelLevi
import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalConnected
import Langlands.Representation.RealReductive.CompactInducingParameter

/-! # Irreducibility of the unitary principal series of complex Sp and odd SO -/

set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical
open SplitBC ClassicalForm Langlands.RealReductive

/-- Every normalized unitary principal series of the two complex families is
irreducible, with no regularity or positive rank hypothesis. -/
theorem bcPrincipalSeriesIrreducible (b : Family) (n : ℕ) :
    BCPrincipalSeriesIrreducibleStatement b n := by
  intro d hd
  let _ := bc_connectedSpace b n
  exact (bcBorel b n).pair.isIrreducible_complexPrincipalSeries (bcComplexStructure b n)
    (bcBorel_minimal b n) (bcBorel_zeroLevi_abelian b n)
    (bcInducing b (dataCharacter d)) (continuous_bcInducing b _) (bcExponent b d)
    (bcExponent_re b d hd)

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
