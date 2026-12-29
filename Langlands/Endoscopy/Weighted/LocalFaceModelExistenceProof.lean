import Langlands.Endoscopy.Weighted.LocalFaceModelReduction
import Langlands.GroupScheme.IntegralModel.ReductiveModelTorusIsoProof

/-! # Realization of an unramified Levi face over the ring of integers -/

namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard
open scoped ValuativeRel

universe u v a b c

/-- The prescribed identification with the zero roots of a rational cocharacter
is realized by a closed immersion of the given integral models. -/
theorem localFaceModelStatement_holds {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    (π : UnramifiedQuotient F Γ) (p : ℕ) [Fact p.Prime] [CharP F p] :
    LocalFaceModelStatement.{u, v, a, b, c} π p :=
  localFaceModel_of_reductiveModelTorusIso IntegralModel.reductiveModelTorusIso π p

end Langlands.Endoscopy.Weighted
