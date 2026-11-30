# Renard VI.5.4 and V.4.8: length at most two for maximal-Levi supercuspidal induction

The module proves the published proposition
`Langlands.Aubert.General.RepresentedParabolic.MaximalLeviSupercuspidalInductionLengthBoundStatement`
(module `Langlands.Representation.Exponents.MaximalLeviSupercuspidalLengthTwoStatement`)
by the theorem

```lean
theorem maximalLeviSupercuspidalInductionLengthBound :
    MaximalLeviSupercuspidalInductionLengthBoundStatement.{u, v}
```

with the field universe `u` and the representation-carrier universe `v`
independent.

The source is David Renard, *Représentations des groupes réductifs p-adiques*,
French version of 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`: VI.5.4 Theorem, which
bounds the length of `i_P^G(ρ)` for an irreducible supercuspidal `ρ` by `l(M)`
(printed pp.173–174 / PDF pp.179–180), together with V.4.8, which gives
`l(M) = 2` for a maximal Levi subgroup (printed p.122 / PDF p.128).

## What is proved

Let `k` be a nonarchimedean local field (with `T2Space k`) and `G` a connected
reductive group over `k` whose rational points, with the point topology
`RationalPointFamily.pointTopology`, form a locally compact nonarchimedean
group. Let `p : P ⟶ G` be an actual rational parabolic that is proper
(`¬ IsIso p`) and maximal: every factorization `j ≫ q = p` through a rational
parabolic `q` has `j` or `q` an isomorphism. Let `l : M ⟶ P` be a rational
Levi subgroup and `r : U ⟶ P` a matching geometric unipotent radical, with the
multiplication `subgroupMultiplication l r` an isomorphism, and give `M(k)` the
topology `leviPointTopology l hl`. If `ρ : SmoothRep.{0,u,v} ℂ (rationalPoints M)`
is irreducible and supercuspidal, meaning that its normalized Jacquet module
along every proper actual rational parabolic of `M` is trivial, then

```lean
repLength ((leviInductionFunctor p l r hp hr hl hmul).obj ρ).representation ≤ 2.
```

No finite-length, admissibility, standardness or Weyl-group hypothesis is
added; the statement's topologies and universes are used unchanged.

## Implemented proof

The proof is a single application of two theorems of the Library:

```lean
maximalLeviSupercuspidalLengthBound_of_cuspidalSplitting
  representedCuspidalRemainderSplitting.{u, max u v}
```

- `maximalLeviSupercuspidalLengthBound_of_cuspidalSplitting` (module
  `Langlands.Representation.Exponents.MaximalLeviSupercuspidalGeometricReduction`)
  derives `MaximalLeviSupercuspidalInductionLengthBoundStatement.{u, v}` from the
  single premise `RepresentedCuspidalRemainderSplittingStatement.{u, max u v}`.
- `representedCuspidalRemainderSplitting` (module
  `Langlands.Representation.Exponents.RepresentedCuspidalRemainderSplittingProof`)
  proves `RepresentedCuspidalRemainderSplittingStatement.{u, v}` for independent
  universes; it is used here at the carrier universe `max u v`, the universe of
  the induced representation `i_P ρ`. This is the objectwise two-summand form of
  Renard VI.3.5: every smooth representation is the coproduct of a supercuspidal
  part and a part with no nonzero supercuspidal subquotient.

Inside the reduction, the argument follows Renard's proof of VI.5.4:

1. `maximalLeviSupercuspidalLengthBound_of_cuspidalSplitting` passes the proved
   represented geometric lemma `representedGeometricLemma` (module
   `Langlands.Representation.Geometric.RepresentedGeometricLemmaProof`, Renard
   VI.5.1) as the geometric-lemma argument of the conditional reduction
   `maximalLeviSupercuspidalLengthBound_of_geometricLemma_cuspidalSplitting`,
   together with the splitting. That reduction turns the splitting into the
   exclusion of supercuspidal subquotients from proper induction (VI.5.2) by
   `leviInductionNoSupercuspidalSubquotient_of_cuspidalRemainderSplitting`.
2. `maximalLeviSupercuspidalLengthBound_of_geometricLemma_properInductionExclusion`
   obtains VI.5.3(ii) by `leviJacquetInductionNoSupercuspidal_of_geometricLemma`
   (module `Langlands.Representation.Exponents.LeviJacquetNonSupercuspidalReduction`):
   for a parabolic `Q = LU` whose Levi `L` is not `G(k)`-conjugate to `M`, every
   irreducible subquotient of `r_Q i_P ρ` has a nonzero normalized Jacquet module
   along some proper actual parabolic of `L`.
3. `maximalLeviSupercuspidalJacquetLengthWitness_of_geometricLemma_noSupercuspidal`
   builds the Jacquet-length witness. The proved `maximalLeviParabolicFamily`
   (module `Langlands.GroupScheme.Rational.MaximalLeviParabolicFamilyProof`)
   supplies at most two actual rational parabolics containing `M` as Levi, pairwise
   not rationally conjugate, such that every rational parabolic whose Levi is
   rationally conjugate to `M` is rationally conjugate to one of them. The
   geometric lemma gives, for each of them, a finite filtration of the Jacquet
   module of `i_P ρ` indexed by double cosets. As in Renard VI.5.1, the graded
   piece of a double coset is `pieceFunctor` (module
   `Langlands.Representation.Geometric.RepresentedGeometricLemmaStatement`): the
   normalized Jacquet module of `ρ` along a parabolic `P'` of `M`, then pullback
   along the conjugation by the double-coset representative, then normalized
   induction to the target Levi. When `P'` is proper, the Jacquet module of `ρ`
   along `P'` is trivial because `ρ` is supercuspidal, and the whole piece is
   trivial after pullback and induction (`pieceFunctor_subsingleton_of_proper`,
   module `Langlands.Representation.Geometric.RepresentedCuspidalLength`). When
   `P'` is all of `M` (a full-source index), the piece is irreducible because `ρ`
   is and the outer Levis are isomorphic, so it has length one
   (`isomorphicLeviCuspidalLength`, module
   `Langlands.Representation.Geometric.RepresentedCuspidalLengthBudget`). The
   total Jacquet length over the family is therefore the number of full-source
   indices, and the survivor count
   `hasRepresentedJacquetLengthWitness_of_separated_geometric_family` (module
   `Langlands.Representation.Geometric.MaximalLeviParabolicBudget`) bounds that
   number by two, following the numerical argument of VI.5.4 for a maximal Levi
   (where V.4.8 gives `l(M) = 2`). Every irreducible
   subquotient of `i_P ρ` has a nonzero image under one of the family's Jacquet
   functors, by VI.2.1, exactness of Jacquet functors and VI.5.3(ii)
   (`exists_conjugateLevi_supercuspidal_jacquetQuotient`, module
   `Langlands.Representation.Exponents.LeviSupercuspidalInductionDetection`), with
   nontriviality transported to the family member by
   `nontrivial_leviJacquet_of_range_eq_comp_innerIso`.
4. `maximalLeviSupercuspidalLengthBound_of_jacquetLengthWitness` (module
   `Langlands.Representation.Exponents.RepresentedJacquetLengthWitnessReduction`)
   concludes `repLength (i_P ρ) ≤ 2` from this witness with the exact-family
   length bound and the exactness of Jacquet functors.

The theorem uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
