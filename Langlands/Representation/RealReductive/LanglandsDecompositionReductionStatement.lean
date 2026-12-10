import Langlands.Representation.RealReductive.LanglandsDecompositionStatement
import Langlands.Representation.RealReductive.TorusCentralizerStatement

/-! # The Langlands decomposition from the connectedness of torus centralizers -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- The two forms of the connectedness of torus centralizers in
`TorusCentralizerStatement` (Borel 1991, Corollary 11.12, printed p. 152) imply the Langlands
decomposition for linear real reductive groups of inner type in
`LanglandsDecompositionStatement` (Clozel–Delorme 1990, §1.2, printed p. 197; Knapp 1986,
§V.5, printed p. 133), at the same universes `u` of the ambient algebra and `v` of the
topological group. -/
def LanglandsDecompositionReductionStatement : Prop :=
  TorusCentralizerStatement.{u, v} → LanglandsDecompositionStatement.{u, v}

end Langlands.RealReductive
