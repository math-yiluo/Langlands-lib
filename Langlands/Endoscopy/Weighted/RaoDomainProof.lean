import Langlands.Endoscopy.Weighted.RaoDomainReduction
import Langlands.Endoscopy.Weighted.RaoGradingProof
import Langlands.Endoscopy.Weighted.RaoParabolicProof
import Langlands.Endoscopy.Weighted.RaoFormsProof

/-! # The rational orbit as an open density domain (MW II.1.5) -/

namespace Langlands.Endoscopy.Weighted.Unramified

universe t w z

/-- For a characteristic-zero nonarchimedean local field, a rational cocharacter adapted to an
`𝔰𝔩₂`-triple (or zero) and an invariant pairing, the rational parabolic orbit `raoDomain` is
open, is stable under a dilation of norm greater than one, and carries the density data of
`RaoDomainStatement`. -/
theorem raoDomain_openDensity : RaoDomainStatement.{t, w, z} :=
  raoDomain_of_inputs raoGrading raoParabolic raoForms

end Langlands.Endoscopy.Weighted.Unramified
