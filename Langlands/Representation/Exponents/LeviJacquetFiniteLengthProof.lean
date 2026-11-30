import Langlands.Representation.Exponents.LeviJacquetFiniteLengthReduction
import Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof
import Langlands.Representation.Smooth.Admissibility.HoweProof
import Langlands.Representation.Exponents.LeviJacquetFiniteTypeProof
import Langlands.Representation.Exponents.ArbitraryParabolicJacquetAdmissibilityProof

/-! # Normalized parabolic restriction preserves finite length (Renard VI.6.4): proof -/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

/-- Renard VI.6.4 for represented parabolics: for every actual rational parabolic `P = MN`
of a connected reductive group over a nonarchimedean local field, the normalized Jacquet
functor `r_P^G` sends smooth representations of `G(F)` of finite length to smooth
representations of `M(F)` of finite length. -/
theorem leviJacquetFiniteLength : LeviJacquetFiniteLengthStatement.{u, v} :=
  leviJacquetFiniteLength_reduction rationalPointsFiniteLengthAdmissible
    SmoothRep.rationalPointsFinitelyGeneratedAdmissibleFiniteLength leviJacquetFiniteType
    arbitraryParabolicJacquetAdmissibility

end Langlands.Aubert.General.RepresentedParabolic
