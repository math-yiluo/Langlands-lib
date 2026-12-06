# The quotient of the opposite induction from generic intertwiners

The module `Langlands.Covering.KazhdanPatterson.KPOppositeMultiplicityOneReduction`
proves
```
theorem kpOppositeQuotientSubrepresentation_of_inputs
    (h3 : KPOppositeGenericIntertwinerStatement.{u})
    (h2 : KPOppositeHeckeSpecializationStatement.{u}) :
    KPOppositeQuotientSubrepresentationStatement.{u}
```
It derives the statement of
[KPOppositeMultiplicityOneStatement](KPOppositeMultiplicityOneStatement.md)
from the two statements of
[KPOppositeFamilyInputStatements](KPOppositeFamilyInputStatements.md), which
enter as hypotheses. This file does not prove those two statements.

## The result

Let \(F\) be a nonarchimedean local field with \(n\) invertible in \(F\),
\(\sigma\) a central \(2\)-cocycle of \(\mathrm{GL}_r(F)\) with values in the
\(n\)-th roots of unity, \(D\) an open local splitting, \(\varepsilon\) a
faithful coefficient character, \(B\) a block shape of \(r\), and \(\tau\) an
irreducible genuine representation of the covered Levi \(\tilde M\) of
\(B\). Write \(i(\tau)\) and \(\bar i(\tau)\) for the normalized inductions
from the standard and the opposite parabolic (`kpNormalizedInduction`,
`kpOppositeNormalizedInduction`) and \(r\) for the normalized Jacquet functor
of the standard parabolic. If \(\tau\) occurs with multiplicity one in
\(r(i(\tau))\) and in \(r(\bar i(\tau))\), then every irreducible quotient
\(\pi\) of \(\bar i(\tau)\) is isomorphic to every irreducible
subrepresentation \(Z\) of \(i(\tau)\)
(`kpOppositeQuotient_iso_subrepresentation_of_inputs`), provided:

- (generic intertwiners, `KPOppositeGenericIntertwinerStatement`) for
  integers \(a_1,\dots,a_k\) that are pairwise distinct and the twists
  \(\tau_s\) of \(\tau\) by \(\prod_i|\det x_i|^{s a_i}\), only finitely many
  real \(s\) admit no nonzero intertwiner \(\bar i(\tau_s)\to i(\tau_s)\);
- (specialization, `KPOppositeHeckeSpecializationStatement`) for a compact
  open subgroup \(K\) and admissible \(\tau\), if for infinitely many \(s\)
  some intertwiner \(\bar i(\tau_s)\to i(\tau_s)\) is nonzero on a
  \(K\)-fixed vector, then for every \(s\) there is a nonzero map
  \(\bar i(\tau_s)^K\to i(\tau_s)^K\) commuting with the compressed actions
  \(v\mapsto e_K(gv)\).

## Auxiliary results

- `exists_kpCompactOpenSubgroup_basis`: the cover of \(\mathrm{GL}_r(F)\) has
  a sequence of compact open subgroups forming a neighbourhood basis of the
  identity. For \(r=s+1\) it is the sequence `kpLevelOpenSubgroup` with
  `isCompact_kpLevelSubgroup` and `exists_isKPGoodLevel_subset`. For \(r=0\)
  (`exists_kpCompactOpenSubgroup_basis_zero`) the splitting \(D\) is defined
  on a subsingleton, its open image is \(\{1\}\), so the trivial subgroup is
  compact and open.
- `coveredLeviBlockRealPowerTwistIsoOfEqZero`: twisting by the block
  character with all exponents zero is isomorphic to the identity, since the
  character is trivial (`twist_one`).
- `kpCoveredLevi_isAdmissible_of_isIrreducible`: an irreducible genuine
  representation of a covered Levi is admissible, from
  `kpStandardLevi_isAdmissible_of_isIrreducible` after writing the block
  shape as a root shape (`CuspidalSupportReduction.exists_kpRootShape_eq`).
- `kpNormalizedInduction_obj_hasFiniteLength`: \(i(\tau)\) has finite length,
  from `kpParabolic_normalizedInduction_hasFiniteLength` through the
  identification of `kpNormalizedInduction` with normalized parabolic
  induction (`trivialRadicalNormalizedInductionIso`).
- `kpOppositeQuotient_iso_of_isSubquotient`: if \(\tau\) occurs with
  multiplicity one in \(r(\bar i(\tau))\), \(P\) is an irreducible quotient
  of \(\bar i(\tau)\), and \(E\) is an irreducible subrepresentation of
  \(i(\tau)\) that is a subquotient of \(\bar i(\tau)\), then \(P\cong E\).
- `exists_kpOpposite_compressed_of_inputs`: from the two hypotheses, inside
  every open subgroup \(U\) of the cover there is a compact open subgroup
  \(K\) with a nonzero map \(T:\bar i(\tau)^K\to i(\tau)^K\) commuting with
  the compressed actions.

## Proof

*Compressed map.* Fix \(U\) and take \(a_i=i\) for the blocks
\(i=0,\dots,k-1\), which are pairwise distinct. By the generic intertwiner
hypothesis, every real \(s\) outside a finite set has a nonzero intertwiner
\(f:\bar i(\tau_s)\to i(\tau_s)\) and a vector \(v\) with \(f(v)\neq0\); by
smoothness \(v\) is fixed by an open subgroup, and some member \(L_j\) of the
basis above lies in \(U\) and fixes \(v\). Since the basis is countable and
the reals are not, one index \(j\) serves infinitely many \(s\)
(`exists_index_infinite_setOf`). The specialization hypothesis for
\(K=L_j\), with the admissibility of \(\tau\), gives at \(s=0\) a nonzero map
\(\bar i(\tau_0)^K\to i(\tau_0)^K\) commuting with the compressed actions.
Since \(\tau_0\cong\tau\), it is transported to \(\bar i(\tau)^K\to
i(\tau)^K\) by `Hecke.exists_compressed_of_iso`.

*Socle.* By `kpNormalizedInduction_socle_of_jacquetMultiplicityOne` and the
multiplicity-one hypothesis for \(i(\tau)\), all irreducible
subrepresentations of \(i(\tau)\) are isomorphic to one representation
\(X\); in particular \(Z\cong X\). Choose a nonzero \(z_0\in Z\) and an open
subgroup \(U\) fixing it, and let \(K\subseteq U\) and \(T\) be as above.
Then every irreducible subrepresentation of \(i(\tau)\), being isomorphic to
\(Z\), has a nonzero \(K\)-fixed vector
(`Hecke.exists_fixedVector_ne_zero_of_iso`).

*Common constituent.* Since \(i(\tau)\) has finite length and \(T\neq0\),
`Hecke.exists_irreducible_subrepresentation_isSubquotient_of_compressed`
gives an irreducible subrepresentation \(E\) of \(i(\tau)\) that is a
subquotient of \(\bar i(\tau)\).

*Identification.* `kpOppositeQuotient_iso_of_isSubquotient` gives
\(\pi\cong E\), and \(E\cong X\cong Z\). Its proof works with the Jacquet
functor \(J\) of the standard parabolic, which is exact
(`jacquetFunctor_mapsShortExactIntertwiners`), and with \(Q=\bar i(\tau)\),
which has finite length because it is isomorphic, by conjugation with the
reversal matrix of \(B\) (`inductionConjugationIsoApp`), to the parabolic
induction of the conjugate of \(\tau\) for the reversed block shape.

- \(\tau\) is a subquotient of \(J(P)\): the quotient map
  \(\bar i(\tau)\to P\) is nonzero, and
  `kpUpperJacquet_hasOppositeInducingSubobject` applies.
- \(\tau\) is a subquotient of \(J(E)\): \(E\) embeds into \(i(\tau)\), and
  `isSubquotient_jacquetFunctor_of_injective_induction` applies.
- \(P\) is a quotient of \(Q\), and \(\tau\) occurs with multiplicity one in
  \(J(Q)\). `SmoothRep.multiplicity_one_of_exactImage` then says that every
  irreducible subquotient of \(Q\) whose Jacquet module contains \(\tau\) is
  isomorphic to \(P\); applied to \(E\) this gives \(P\cong E\).

The final theorem `kpOppositeQuotientSubrepresentation_of_inputs` unfolds
`KPOppositeQuotientSubrepresentationStatement` and applies
`kpOppositeQuotient_iso_subrepresentation_of_inputs`.

The proof of `exists_kpOpposite_compressed_of_inputs` raises
`maxHeartbeats` to 2000000: elaborating the family of sets of exponents
\(s\) built from the two inductions exceeds the default limit.

## Relation to the source

Kaplan, Lapid and Zou, Lemma 5.8, give a condition on the cuspidal supports
of the blocks under which \(\tau\) occurs with multiplicity one in
\(r(i(\tau))\), and add that \(i(\tau)\) has a unique irreducible
subrepresentation, \(\bar i(\tau)\) a unique irreducible quotient, and that
it occurs with multiplicity one in \(\mathrm{JH}(i(\tau))=\mathrm{JH}(\bar
i(\tau))\), the equality of Proposition 5.2(5). This module does not use a
comparison of Jordan–Hölder multisets. It exhibits the irreducible
subrepresentation of \(i(\tau)\) as a subquotient of \(\bar i(\tau)\)
directly, by a compressed map of fixed vectors obtained from intertwiners in
an unramified family (see
[CompressedSubquotient](../../Representation/Hecke/CompressedSubquotient.md)),
and concludes with the exactness of the Jacquet functor and the
multiplicity-one hypothesis.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group over
  a non-archimedean local field*, Representation Theory 27 (2023),
  Proposition 5.2(5) (p. 1069), Lemma 5.8 (p. 1071).
  [Journal article](https://doi.org/10.1090/ert/659)
