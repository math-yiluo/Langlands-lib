import Langlands.Global.RankinSelberg.RealStandardClosedReverseDominance
import Langlands.Representation.Archimedean.RealLanglandsConstituentDominanceProof

/-! # The Casselman–Wallach word-seminorm bound for real general linear groups -/

namespace Langlands.Archimedean

universe uV uE₁ uE₂

/-- The word-seminorm bound for the actual smooth vectors of arbitrary real
Banach realizations of the stated Harish-Chandra data. -/
theorem realSmoothCasselmanWallachBound : RealSmoothCasselmanWallachBoundStatement.{uV, uE₁, uE₂} :=
  realSmoothCasselmanWallachBound_of_constituentDominance realLanglandsConstituentDominance

end Langlands.Archimedean
