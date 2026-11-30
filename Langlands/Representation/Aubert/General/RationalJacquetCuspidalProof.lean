import Langlands.Representation.Aubert.General.RationalJacquetCuspidalReduction
import Langlands.Representation.Aubert.General.RationalSupportCategoryJacquetVanishingProof

/-! # Jacquet cuspidality of the actual support objects: proof -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- The cuspidality behind Aubert's erratum, Remark (1) on printed p. 4690, on
the actual standard rational-point families: for every smooth `E` in the actual
support category `Alg({I})`, the actual normalized Jacquet module `r_I(E)` is
cuspidal inside the closed Levi `levi i ν I`. The reduction to full smooth Jacquet vanishing
outside the support (root counting and normalized Jacquet transitivity) is
applied to the proof of that vanishing statement. -/
theorem rationalJacquetCuspidal :
    RationalJacquetCuspidalStatement.{u, v} :=
  rationalJacquetCuspidal_of_jacquetVanishing.{u, v}
    rationalSupportCategoryJacquetVanishing.{u, v}

end Langlands.Aubert.General.RationalPointFamily
