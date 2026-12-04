# Jordan–Hölder comparison for associated cuspidal data of covered standard Levis

The theorem `Langlands.KazhdanPatterson.kpLeviCuspidalJordanHolder_of_inputs`
proves `KPLeviCuspidalJordanHolderStatement.{u}` from four propositions at the
same universe level. [Target statement](CoverCuspidalJordanHolderStatement.md)

- `KPLeviParabolicGeometryStatement` gives compact subgroup containment in the
  lifted radicals, continuity of the Levi projections, and equality of the
  numbers of simple roots for conjugate standard Levis.
- `KPLeviParabolicStagesStatement` gives transitivity of normalized Jacquet
  restriction and induction.
- `KPLeviCuspidalTheoryStatement` supplies cuspidal embeddings, finite length of
  cuspidal inductions, association from a common irreducible subquotient, and a
  nonzero intertwiner from association.
- `KPLeviCuspidalGeometricLemmaStatement` gives the filtration of a Jacquet
  module of cuspidal induction and describes its graded pieces.

Write \(\widetilde M_I\) for `kpStandardLevi σ I`, \(i^K_I\) for normalized
induction into \(\widetilde M_K\), and \(r^K_J\) for normalized Jacquet restriction
to \(\widetilde M_J\). A cuspidal datum \((I,\rho)\) consists of an irreducible
smooth representation of \(\widetilde M_I\) whose proper standard Jacquet modules
vanish. Conjugation by a lift \(g\) of a permutation matrix acts by the functor
`Aubert.General.conjugationFunctor g hg`, where `hg` identifies the Levis under
conjugation. Write \({}^g\rho\) for the conjugate representation.

## Comparison inside a Levi with one additional simple root

For \(L=I\cup\{c\}\) with \(c\notin I\), the family of Jacquet functors for the
comparison runs over `RootSubsetsOfCard L I.card`, the subsets \(J\subseteq L\)
with \(|J|=|I|\). Their lengths on \(i^L_I\rho\) sum to at most two by
`sum_repLength_kpLeviJacquet_le_two`. In each geometric-lemma filtration all
nonzero grades are full. A nonzero non-full grade would come from a proper
subset \(J'\subsetneq J\) of cardinality \(|I|\). Each full grade is an
irreducible conjugate of \(\rho\). For a representative \(w\) of a full grade,
`rankOne_eq_of_lt_iff` recovers the target \(J\) and the permutation coset from
the order of \(w(c)\) and \(w(c+1)\). The geometric lemma distinguishes the
full grades by their cosets. This bounds the number of full grades across the
whole family by two. [Block combinatorics](CoverRootCombinatorics.md)

Every irreducible subquotient \(X\) of \(i^L_I\rho\) embeds in an induction from
a cuspidal datum \((J,\theta)\). The common subquotient gives association, hence
\(|J|=|I|\). Frobenius reciprocity makes \(r^L_J X\) nonzero. This is
`exists_nontrivial_kpLeviJacquet_of_isSubquotient`. The same adjunction proves
`nonempty_equiv_of_sum_repLength_eq_one`. If \(Y\) has total Jacquet length one
and maps nontrivially into both \(i^L_I\rho\) and \(i^L_{I'}\rho'\), the adjoint
maps force the nonzero Jacquet modules at \(I\) and \(I'\) to be the same
irreducible module. The adjoints identify both inducing representations with
that module, giving isomorphic inductions. [Functor lemmas](CoverLeviFunctorBasics.md)

For data related by \(\rho'\cong{}^g\rho\),
`IsKPStandardCuspidal.of_conjugate` gives cuspidality of \(\rho'\), and
conjugation and isomorphism preserve irreducibility. The equality \(|I'|=|I|\)
lets the same length bound and detection argument apply to \(i^L_{I'}\rho'\).
`haveSameJordanHolderFactors_kpLeviInduction_rankOne` applies
`haveSameJordanHolderFactors_of_dependentFamilyLength_le_two`, using exactness of
the Jacquet functors and the two nonzero intertwiners supplied by association
with \(g\) and \(g^{-1}\). The length-one implication applies to each
subrepresentation on which either intertwiner is nonzero, using its inclusion
as the other nonzero map. The criterion gives the equality with multiplicities.
[Length criterion](../../Representation/Exponents/DependentFamilyLengthTwoMatching.md)

## Passage to the ambient covered Levi

`haveSameJordanHolderFactors_kpLeviInduction_of_le` transports the comparison
from \(\widetilde M_L\) to \(\widetilde M_K\). The functor \(i^K_L\) is exact and
sends each subquotient of \(i^L_I\rho\) to a subquotient of the finite-length
representation \(i^K_L i^L_I\rho\cong i^K_I\rho\). The exact-functor comparison
therefore applies, and the natural isomorphisms for induction in stages identify
the results with the two inductions into \(\widetilde M_K\).

The chain argument inducts on `(descentPairs I w).card`, the number of reversed
coordinate pairs from distinct blocks of \(M_I\) for the permutation \(w\) of the
given lift \(g\). If every cut \(c\notin I\) satisfies \(w(c)<w(c+1)\),
`rootSame_of_noDescent` gives \(I'=I\) and \(g\in\widetilde M_I\). Inner
conjugation then gives isomorphic inductions, which have finite length.
Otherwise a descent \(c\notin I\) belongs to \(K\), and `exists_adjacentSwap`
swaps the two blocks meeting at \(c\). Its lift \(h\) lies in
\(\widetilde M_{I\cup\{c\}}\), carries \(\widetilde M_I\) onto
\(\widetilde M_{I''}\), and gives the rank-one comparison inside the merged
Levi. The conjugate \({}^h\rho\) is irreducible and cuspidal. The remaining
lift \(gh^{-1}\) conjugates \(\widetilde M_{I''}\) onto \(\widetilde M_{I'}\)
and has fewer reversed pairs. Functorial composition of conjugations identifies
the resulting representation with \(\rho'\). The induction hypothesis and
transitivity of the Jordan–Hölder comparison finish the proof.

## Sources

- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive
  p-adic groups. I*, Ann. Sci. ÉNS (4) 10 (1977), §§2.14–2.17, printed pp. 449–450.
  The formal proof uses their additive Jacquet length and their elementary maps,
  realized in type A by adjacent block swaps. Literature ID
  `bernstein-zelevinsky-1977-induced-i`, SHA-256
  `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`.
- E. Kaplan and D. Szpruch, *A note on the representation theory of central
  extensions of reductive p-adic groups*, Comm. Algebra 51 (2023), §3, printed
  p. 4369. The geometric lemma and conjugation by lifted Weyl representatives
  supply the covered setting of the argument. Literature ID
  `kaplan-szpruch-2023-central-extensions`, SHA-256
  `a1d8dd15ccce446b61ddd6f14766dbb194ade104968a776d621f64eeaf55d0cb`.
