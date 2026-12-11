import Langlands.Representation.RealReductive.LanglandsDecompositionReduction
import Langlands.Representation.RealReductive.HullTorusCentralizerProof
import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof

/-!
# The Langlands decomposition for groups of inner type

This module proves `LanglandsDecompositionStatement`: for a linear real reductive group of inner
type and a parabolic pair `P`, `P_A = P`, `Z_G(A) = P ∩ θ(P)`, and the Levi group `Z_G(A)` is of
inner type and inherits connected real points.

The proof applies `langlandsDecomposition_of_torusCentralizer` (a proof of
`LanglandsDecompositionReductionStatement`) to the two halves of `TorusCentralizerStatement`:
`adjointTorusCentralizerStatement : AdjointTorusCentralizerStatement` and
`hullTorusCentralizer : HullTorusCentralizerStatement`.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- **The Langlands decomposition for groups of inner type** (design note S5.1′). -/
theorem langlandsDecomposition : LanglandsDecompositionStatement.{u, v} :=
  langlandsDecomposition_of_torusCentralizer
    ⟨adjointTorusCentralizerStatement, hullTorusCentralizer⟩

end Langlands.RealReductive
