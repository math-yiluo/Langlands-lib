import Langlands.Representation.Families.RenardFamilyLeviInductionFiniteTypeReduction
import Langlands.Representation.Exponents.LeviInductionFiniteTypeProof

/-!
# Renard VI.10.7, Variant, last sentence: proof

Renard 2026, VI.10.7, Variant (printed p.217 / PDF p.223), last sentence: for every actual
rational parabolic `P = MU` of a connected reductive `G` over a nonarchimedean local field,
normalized parabolic induction `i_P^G` sends a smooth `(M(F), B)`-module that is finitely
generated over `B[M(F)]` to one that is finitely generated over `B[G(F)]`.

The proof applies the reduction `familyLeviInductionFiniteType_of_leviInductionFiniteType` to
`leviInductionFiniteType`, the Library's proof of the complex VI.7.5 Theorem
`LeviInductionFiniteTypeStatement`.
-/

namespace Langlands.Renard.AlgebraicFamily

universe u' uB' uE'

/-- Renard VI.10.7, Variant, last sentence: for every actual rational parabolic with rational
Levi and matching geometric unipotent radical, and every reduced Noetherian finitely generated
commutative `ℂ`-algebra `B`, the normalized parabolic induction of a smooth `(M(F), B)`-module
finitely generated over `B[M(F)]` is finitely generated over `B[G(F)]`. -/
theorem familyLeviInductionFiniteType : FamilyLeviInductionFiniteTypeStatement.{u', uB', uE'} :=
  familyLeviInductionFiniteType_of_leviInductionFiniteType
    Langlands.Aubert.General.RepresentedParabolic.leviInductionFiniteType.{u', uE'}

end Langlands.Renard.AlgebraicFamily
