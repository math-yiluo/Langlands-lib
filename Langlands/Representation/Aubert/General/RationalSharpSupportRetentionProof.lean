import Langlands.Representation.Aubert.General.SharpSupportRetentionReduction
import Langlands.Representation.Aubert.General.RationalSupportCategoryInductionJacquetProof

/-! # Retention of the support type by the actual terminal cokernel on the rational points

For every connected reductive group over a nonarchimedean local field, with the
literal standard rational-point families and every displayed premise of the
statement, the actual terminal cokernel `E#` of every smooth complex
representation `E` in the actual support category `Alg({I})` lies again in
`Alg({I})`. The proof applies the reduction
`rationalSharpSupportRetention_of_inductionJacquet` to the proof
`rationalSupportCategoryInductionJacquet` of the stability of `Alg({I})` under
every actual composite `i_K r_K` (Renard, Théorème VI.7.2 and Proposition VI.7.3).
-/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- Retention of the support type on the actual rational-point families: for
every nonarchimedean local field, every connected reductive group scheme, every
maximal split torus and generic cocharacter, under all displayed premises of the
statement, the actual terminal cokernel `E#` of every smooth complex
representation `E` (carrier universe `max (u + 1) v`) in the actual support
category `Alg({I})` lies in `Alg({I})`. No finite-length or other extra premise
is used. The field universe `u` and the representation universe `v` are
independent. -/
theorem rationalSharpSupportRetention :
    RationalSharpSupportRetentionStatement.{u, v} :=
  rationalSharpSupportRetention_of_inductionJacquet.{u, v}
    rationalSupportCategoryInductionJacquet.{u, v}

end Langlands.Aubert.General.RationalPointFamily
