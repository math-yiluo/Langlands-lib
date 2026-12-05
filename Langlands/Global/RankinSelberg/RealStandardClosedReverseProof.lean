import Langlands.Global.RankinSelberg.RealStandardClosedReverseDominance
import Langlands.Representation.Archimedean.RealLanglandsConstituentDominanceProof

/-! # Closed reverse intertwiners for real standard modules: the proof -/

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

/-- A Langlands-ordered real standard module of positive rank admits a nonzero
reverse intertwiner whose continuous extension has closed range. The reduction
`realStandardClosedReverse_of_constituentDominance` is applied to strict
Langlands dominance of the proper constituents, `realLanglandsConstituentDominance`,
in universe zero. -/
theorem realStandardClosedReverse : RealStandardClosedReverseStatement :=
  realStandardClosedReverse_of_constituentDominance
    Langlands.Archimedean.realLanglandsConstituentDominance

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
