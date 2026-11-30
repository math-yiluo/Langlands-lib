# Proof that the category of smooth representations is Noetherian

Module `Langlands.Representation.Exponents.SmoothRepNoetherianCategoryProof`, namespace
`Langlands.Aubert.General.RepresentedParabolic`.

The theorem `smoothRepNoetherianCategory` proves the published statement
`SmoothRepNoetherianCategoryStatement.{u, v}` (module
`Langlands.Representation.Exponents.SmoothRepNoetherianCategoryStatement`), with both
universes `u` (field) and `v` (carrier) arbitrary and independent. This is the
Proposition of Renard 2026, VI.7.5 (printed p.186 / PDF p.192): for every nonarchimedean
local field `k`, every connected reductive `G` over `k`, with the canonical topology
`RationalPointFamily.pointTopology` on `G(F)` and any `LocallyCompactSpace` and
`NonarchimedeanGroup` instances for it, the category `SmoothRep.{0, u, v} ℂ (rationalPoints G)`
satisfies `Langlands.Renard.IsNoetherianCategory`: arbitrary subobject unions exist, and
every object of finite type is a Noetherian object (Appendix A.I.2–A.I.3).

The theorem takes no hypotheses. Its axioms are `propext`, `Classical.choice` and
`Quot.sound`.

Source: David Renard, *Représentations des groupes réductifs p-adiques*, French version
dated 9 July 2026, registered as `renard-2026-representations-groupes-reductifs-padiques`
(SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`).

## The proof

The proof is one term: the reduction `smoothRepNoetherianCategory_of_blockInputs` (module
`Langlands.Representation.Exponents.SupercuspidalFiniteTypeNoetherianReduction`) applied
to theorems of the Library. That reduction derives the Proposition in carrier universe
`v` from ten statements: two depend only on the field universe `u`, and the other
eight are taken in carrier universe `max u v`. It applies
`smoothRepNoetherianCategory_of_inputs` (module
`Langlands.Representation.Exponents.SmoothRepNoetherianReduction`) in carrier universe
`max u v`, which argues by strong induction on the Lie dimension of `G`, and then lowers
the carrier universe with `smoothRepNoetherianCategory_of_universeLift`. Its supercuspidal
input, that finitely generated supercuspidal representations are Noetherian, comes from
`supercuspidalFiniteTypeNoetherian_of_inputs` and the VI.3 and VI.4 statements below.
The route differs from Renard's, which uses the faithful exact functor `R` of VI.7.2; the
two reduction modules explain the implemented route.

The ten arguments, in order, are:

1. `GroupScheme.standardCocharacter : StandardCocharacterStatement.{u}`
   (module `Langlands.GroupScheme.Rational.StandardCocharacterProof`).
2. `GroupScheme.relativeRootSystem : RelativeRootSystemStatement.{u}`
   (module `Langlands.GroupScheme.Rational.RelativeRootSystemProof`).
3. The VI.3.3.1 inertia splitting `CuspidalSupport.RationalCuspidalInertiaDecompositionStatement`:
   the reduction `CuspidalSupport.rationalCuspidalInertiaDecomposition_of_jointBasis`
   (module `Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaDecompositionReduction`)
   applied to `CuspidalSupport.rationalCompactRestrictionInertiaDecomposition`,
   `Aubert.General.rationalCuspidalCompactRestriction` and
   `BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`.
4. The VI.3.4 inertia finiteness `CuspidalSupport.RationalCuspidalInertiaFinitenessStatement`:
   the reduction `CuspidalSupport.rationalCuspidalInertiaFiniteness_of_jointBasis`
   (module `Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaFinitenessReduction`)
   applied to condition (KF), `CuspidalSupport.rationalNormKernelFixedLevelFiniteness`, to
   `CuspidalSupport.rationalNormKernelTwistEquivalence` and to
   `BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`.
5. VI.3.2(ii), `CuspidalSupport.rationalNormKernelFiniteRestriction`.
6. The VI.4.1 Hom equivalence `CuspidalSupport.RationalSummandHomEquivalenceStatement`:
   `CuspidalSupport.rationalSummandHomEquivalence_of_smallProgenerator` applied to
   `CuspidalSupport.rationalSummandSmallProgenerator_of_jointBasis`, itself applied to
   `BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`,
   `CuspidalSupport.rationalNormKernelFiniteRestriction` and
   `CuspidalSupport.rationalNormKernelTwistEquivalence` (modules
   `Langlands.Representation.CuspidalSupport.RationalSummandHomEquivalenceReduction` and
   `Langlands.Representation.CuspidalSupport.RationalSummandSmallProgeneratorReduction`).
7. The VI.4.4 Corollary, `CuspidalSupport.rationalSummandEndNoetherian`.
8. VI.1.3, `leviJacquetFiniteType : LeviJacquetFiniteTypeStatement`.
9. The objectwise cuspidal/remainder splitting from VI.3.5,
   `RepresentedCuspidalRemainderSplittingStatement`: the reduction
   `representedCuspidalRemainderSplitting_of_fixedLevelFiniteness` (module
   `Langlands.Representation.Exponents.RepresentedCuspidalRemainderSplittingReduction`)
   applied to `CuspidalSupport.rationalNormKernelFixedLevelFiniteness`,
   `GroupScheme.parabolicDynamic`, `GroupScheme.smoothMaximalSplitTorusConjugacy`,
   `GroupScheme.standardCocharacter`, `GroupScheme.relativeRootSystem` and
   `BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`.
10. The finite proper-parabolic supercuspidality test,
    `finiteProperParabolicSupercuspidalTest : FiniteProperParabolicSupercuspidalTestStatement`.

Each argument is either a theorem of the Library without hypotheses or a reduction of the
Library applied to such theorems; Lean instantiates each at the universes the reduction
requires. In particular condition (KF) of VI.3.4
(`CuspidalSupport.rationalNormKernelFixedLevelFiniteness`, module
`Langlands.Representation.CuspidalSupport.RationalNormKernelFixedLevelFinitenessProof`) is
used at carrier universe `max u v`, and the joint special compact witness
(`BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`, module
`Langlands.BruhatTits.SpecialCompact.JointBasisProof`) at field universe `u`. No
structural input (maximal split torus, relative root system, special compact subgroup,
block decompositions) remains a premise.
