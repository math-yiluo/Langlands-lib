import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof
import Langlands.Representation.RealReductive.InfinitesimalCharacterFinitenessProof

/-! # Finiteness and finite length at an infinitesimal character -/

namespace Langlands.RealReductive

universe u v w

/-- For a real reductive group of inner type and a fixed infinitesimal character,
there are finitely many irreducible `(𝔤, K)`-modules up to equivalence, and
all admissible `(𝔤, K)`-modules with that character have finite length. -/
theorem infinitesimalCharacterFiniteLength : InfinitesimalCharacterFiniteLengthStatement.{u, v, w} :=
  infinitesimalCharacterFiniteLengthReduction infinitesimalCharacterFiniteness

end Langlands.RealReductive
