import Langlands.Global.RankinSelberg.RealSmoothCasselmanWallachBoundProof

/-! # Casselman–Wallach extension for real general linear groups -/

namespace Langlands.Archimedean

universe uV uE₁ uE₂

/-- Every compact- and Lie-equivariant map from the given Harish-Chandra module
extends to a continuous `GL_(r+1)(ℝ)` intertwiner on the genuine smooth carriers. -/
theorem realSmoothCasselmanWallachExtension :
    RealSmoothCasselmanWallachExtensionStatement.{uV, uE₁, uE₂} :=
  realSmoothCasselmanWallachExtension_of_bound realSmoothCasselmanWallachBound

end Langlands.Archimedean
