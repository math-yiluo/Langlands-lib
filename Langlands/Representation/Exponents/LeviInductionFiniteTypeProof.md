# Proof that normalized parabolic induction preserves finite type

Module `Langlands.Representation.Exponents.LeviInductionFiniteTypeProof`, namespace
`Langlands.Aubert.General.RepresentedParabolic`.

The theorem `leviInductionFiniteType` proves the published statement
`LeviInductionFiniteTypeStatement.{u, v}` (module
`Langlands.Representation.Exponents.LeviInductionFiniteTypeStatement`), with the field
universe `u` and the carrier universe `v` arbitrary and independent. This is the Theorem of
Renard 2026, VI.7.5 (printed p.187 / PDF p.193). For every nonarchimedean local field `k`,
every connected reductive `G` over `k` with the canonical topology on `G(F)` and any
`LocallyCompactSpace` and `NonarchimedeanGroup` instances for it, every actual rational
parabolic `p : P ⟶ G` (`IsParabolicSubgroup p`), every rational Levi `l : M ⟶ P`
(`IsRationalLeviSubgroup l`) and every geometric unipotent radical `r : U ⟶ P`
(`LeviSubgroup.IsGeometricUnipotentRadical r`) with `IsIso (subgroupMultiplication l r)`,
with `M(F)` carrying `leviPointTopology l hl` and the instances
`leviPoints_locallyCompactSpace` and `leviPoints_nonarchimedeanGroup`, and every smooth
representation `ρ` of `M(F)`: if `ρ.representation.asModule` is finitely generated over
`MonoidAlgebra ℂ (rationalPoints M)`, then the carrier of
`(leviInductionFunctor p l r hp hr hl hmul).obj ρ` is finitely generated over
`MonoidAlgebra ℂ (rationalPoints G)`. The parabolic need not be standard.

The theorem takes no hypotheses. Its axioms are `propext`, `Classical.choice` and
`Quot.sound`.

Source: David Renard, *Représentations des groupes réductifs p-adiques*, French version
dated 9 July 2026, registered as `renard-2026-representations-groupes-reductifs-padiques`
(SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`).

## The proof

The proof is one term: the reduction `leviInductionFiniteType_of_inputs` (module
`Langlands.Representation.Exponents.LeviInductionFiniteTypeReduction`) applied to five
theorems. That reduction argues by strong induction on the Lie dimension of `G`, through
the represented geometric lemma, the supercuspidal part of the induced representation and
its Jacquet modules along finitely many proper parabolics; it uses neither standard
parabolics nor the VI.7.2 embedding, and its Markdown page explains the route. The five
arguments are:

1. `smoothRepNoetherianCategory.{u, max u v}`: the Proposition of VI.7.5 at carrier
   universe `max u v`, proved without hypotheses in the module
   `Langlands.Representation.Exponents.SmoothRepNoetherianCategoryProof`, which this
   module imports.
2. `representedGeometricLemma : RepresentedGeometricLemmaStatement.{u, v}`, the
   represented geometric lemma of VI.5.1 (module
   `Langlands.Representation.Geometric.RepresentedGeometricLemmaProof`).
3. `leviJacquetFiniteType : LeviJacquetFiniteTypeStatement.{u, v}`, the Proposition of
   VI.1.3 (module `Langlands.Representation.Exponents.LeviJacquetFiniteTypeProof`).
4. The objectwise cuspidal/remainder splitting from VI.3.5,
   `RepresentedCuspidalRemainderSplittingStatement.{u, max u v}`: the reduction
   `representedCuspidalRemainderSplitting_of_fixedLevelFiniteness` (module
   `Langlands.Representation.Exponents.RepresentedCuspidalRemainderSplittingReduction`)
   applied to condition (KF) of VI.3.4, `CuspidalSupport.rationalNormKernelFixedLevelFiniteness`,
   to `GroupScheme.parabolicDynamic`, `GroupScheme.smoothMaximalSplitTorusConjugacy`,
   `GroupScheme.standardCocharacter`, `GroupScheme.relativeRootSystem` and to the joint
   special compact witness `BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`.
5. `finiteProperParabolicSupercuspidalTest :
   FiniteProperParabolicSupercuspidalTestStatement.{u, max u v}` (module
   `Langlands.Representation.Exponents.FiniteProperParabolicSupercuspidalTestProof`).

Each argument is a theorem of the Library without hypotheses or a reduction of the Library
applied to such theorems, so no structural input remains a premise.
