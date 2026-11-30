import Langlands.Representation.Exponents.SmoothRepNoetherianCategoryProof
import Langlands.Representation.Exponents.LeviInductionFiniteTypeReduction
import Langlands.Representation.Geometric.RepresentedGeometricLemmaProof

/-! # Normalized parabolic induction preserves finite type: proof

Renard 2026, VI.7.5, Theorem (printed p.187 / PDF p.193), for every actual rational
parabolic with rational Levi and matching geometric unipotent radical: the normalized
induction of a smooth representation of `M(F)` that is finitely generated over `ℂ[M(F)]`
is finitely generated over `ℂ[G(F)]`.

The proof applies the reduction `leviInductionFiniteType_of_inputs` and supplies each of
its inputs by a theorem of the Library: the Proposition of VI.7.5,
`smoothRepNoetherianCategory`, in carrier universe `max u v`; the represented geometric
lemma `representedGeometricLemma` (VI.5.1); `leviJacquetFiniteType` (VI.1.3); the
represented cuspidal/remainder splitting of VI.3.5; and
`finiteProperParabolicSupercuspidalTest`.
-/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- Renard VI.7.5, Theorem: for every actual rational parabolic `p : P ⟶ G` with rational
Levi `l : M ⟶ P` and matching geometric unipotent radical `r : U ⟶ P`, and every smooth
representation `ρ` of `M(F)` (carriers in an arbitrary universe `v`) that is finitely
generated over `ℂ[M(F)]`, the normalized induction of `ρ` is finitely generated over
`ℂ[G(F)]`. -/
theorem leviInductionFiniteType : LeviInductionFiniteTypeStatement.{u, v} :=
  leviInductionFiniteType_of_inputs
    smoothRepNoetherianCategory.{u, max u v}
    representedGeometricLemma
    leviJacquetFiniteType
    (representedCuspidalRemainderSplitting_of_fixedLevelFiniteness
      CuspidalSupport.rationalNormKernelFixedLevelFiniteness
      GroupScheme.parabolicDynamic GroupScheme.smoothMaximalSplitTorusConjugacy
      GroupScheme.standardCocharacter GroupScheme.relativeRootSystem
      BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence)
    finiteProperParabolicSupercuspidalTest

end Langlands.Aubert.General.RepresentedParabolic
