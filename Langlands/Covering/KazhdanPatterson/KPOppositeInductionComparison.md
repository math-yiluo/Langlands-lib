# Induction from the opposite parabolic of an irreducible induced representation

Module `Langlands.Covering.KazhdanPatterson.KPOppositeInductionComparison`,
namespace `Langlands.KazhdanPatterson`.

This module derives Kaplan, Lapid and Zou, Proposition 5.2(5), for
irreducible products (`KPIrreducibleProductCommutationStatement`) from the
three statements of `KPOppositeFamilyInputStatements`. It assumes them as
hypotheses and does not prove them.

## Setting

\(\tilde G\) is the cover of \(\mathrm{GL}_r(F)\) by the \(n\)-th roots of
unity given by a central cocycle \(\sigma\) with an open local splitting
\(D\), and \(B\) is a block shape of \(r\). For a genuine representation
\(\tau\) of the covered Levi of \(B\), \(i(\tau)\) is
`kpNormalizedInduction` (the standard parabolic) and \(\bar i(\tau)\) is
`kpOppositeNormalizedInduction` (the opposite parabolic). The family
\(\tau_s\) is the twist of \(\tau\) by
\(x\mapsto\prod_i\lvert\det x_i\rvert^{s a_i}\)
(`coveredLeviBlockRealPowerTwist`).

## Results

- `exists_infinite_setOf_of_finite`: if for every real \(s\) outside a
  finite set some index \(j\) of a countable family satisfies \(Q(s,j)\),
  then one \(j\) satisfies \(Q(s,j)\) for infinitely many \(s\). The real
  numbers are uncountable (`Cardinal.not_countable_real`).
- `kpZeroRealTwistIso`: the member \(\tau_0\) of the family, the twist by
  the exponents \(0\cdot a_i\), is isomorphic to \(\tau\); the twisting
  character is trivial.
- `kpGenuineLevi_isAdmissible_of_isIrreducible`: an irreducible genuine
  representation of the covered Levi of \(B\) is admissible. The covered
  Levi of \(B\) is the covered standard Levi `kpStandardLevi σ I` of a set
  \(I\) of simple roots (`exists_kpRootShape_eq`), where
  `kpStandardLevi_isAdmissible_of_isIrreducible` applies with the cuspidal
  theory `kpLeviCuspidalTheory`.
- `kpOppositeInduction_iso_of_inputs`: assume the three statements, let
  \(r=m+1\), and let \(\tau\) be irreducible and admissible with \(i(\tau)\)
  irreducible. Then \(\bar i(\tau)\cong i(\tau)\) as smooth
  representations.
- `kpIrreducibleProductCommutation_of_inputs`: the three statements imply
  `KPIrreducibleProductCommutationStatement`.

## Proof of `kpOppositeInduction_iso_of_inputs`

1. Take the injective exponents \(a_i=i\). By
   `KPOppositeGenericIntertwinerStatement`, for all \(s\) outside a finite
   set some intertwiner \(\bar i(\tau_s)\to i(\tau_s)\) is nonzero on some
   vector \(v\). The vector \(v\) is fixed by an open subgroup, which
   contains a lifted principal congruence subgroup `kpLevelOpenSubgroup σ D j`
   (`exists_isKPGoodLevel_subset`). These subgroups are indexed by \(\mathbb N\)
   and compact (`isCompact_kpLevelSubgroup`). By
   `exists_infinite_setOf_of_finite` one level \(K\) works for infinitely
   many \(s\).
2. `KPOppositeHeckeSpecializationStatement` at \(s=0\) gives a nonzero map
   \(\bar i(\tau_0)^K\to i(\tau_0)^K\) commuting with the operators
   \(e_K\,g\) (`Jacquet.compressedAction`). The isomorphism
   `kpZeroRealTwistIso` and the functoriality of the two inductions
   transport it to a nonzero map \(T:\bar i(\tau)^K\to i(\tau)^K\) with the
   same property (`Hecke.exists_compressed_of_equiv`).
3. `KPOppositeFixedDimensionStatement` gives arbitrarily small compact open
   subgroups at which \(\bar i(\tau)\) and \(i(\tau)\) have fixed spaces of
   the same finite dimension. With \(T\) and the irreducibility of
   \(i(\tau)\), `Hecke.nonempty_equiv_of_compressed_of_finrank_eq` gives an
   equivalence \(\bar i(\tau)\simeq i(\tau)\).

## Proof of `kpIrreducibleProductCommutation_of_inputs`

The block shape is nonempty, so \(r=m+1\). Choose a lift \(g\) of the block
reversal matrix. Conjugation by \(g\) carries the metaplectic tensor product
\(\tau'\) of \((\pi_k,\dots,\pi_1)\) on the reversed shape to a metaplectic
tensor product of \((\pi_1,\dots,\pi_k)\) on the shape \(B\)
(`isGenuineMetaplecticTensorProduct_reverseConjugate`), which is isomorphic
to \(\tau\) by the uniqueness of metaplectic tensor products
(`kpMetaplecticTensorProduct`, with `steinbergKPCocycle_eq_twist_zero`). The
conjugation of induced representations (`inductionConjugationIsoApp`) and
the identification of the cover's normalized inductions with the normalized
inductions of the parabolic triples
(`ClosedSemidirect.trivialRadicalCharacter`, `normalizedInductionIso`) then
give \((\pi_k\times\cdots\times\pi_1)_\omega\cong\bar i(\tau)\). This is the
construction in the proof of `kpProductIrreducibilityCriterion`
(Kaplan–Lapid–Zou, (5.2) and Corollary 5.5).

The representation \(\tau\) is irreducible (the first condition of
`IsGenuineMetaplecticTensorProduct`) and admissible
(`kpGenuineLevi_isAdmissible_of_isIrreducible`). If
\((\pi_1\times\cdots\times\pi_k)_\omega=i(\tau)\) is irreducible,
`kpOppositeInduction_iso_of_inputs` gives \(\bar i(\tau)\cong i(\tau)\), and
composing the two isomorphisms gives
\((\pi_1\times\cdots\times\pi_k)_\omega\cong(\pi_k\times\cdots\times\pi_1)_\omega\)
in the category of genuine representations.

## Relation to the source

Kaplan, Lapid and Zou deduce the consequence for irreducible products from
Proposition 5.2(3) and (5): \((\pi_k\times\cdots\times\pi_1)_\omega\) is
isomorphic to \(\bar i(\tau)\), which has the same Jordan–Hölder multiset as
the irreducible \(i(\tau)\). They prove (5) as Bernstein, Deligne and
Kazhdan prove Lemma 5.4(iii). This module replaces the comparison of
Jordan–Hölder multisets by the three statements of
`KPOppositeFamilyInputStatements`, a generic nonzero intertwiner in an
unramified family, its specialization to fixed vectors, and a fixed-vector
dimension count, and derives only the consequence for irreducible products.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group over
  a non-archimedean local field*, Representation Theory 27 (2023),
  §5.2, (5.2), Proposition 5.2(3) and (5) with their proofs (p. 1069),
  Corollary 5.5 (pp. 1070–1071).
- J. Bernstein, P. Deligne and D. Kazhdan, *Trace Paley–Wiener theorem
  for reductive \(p\)-adic groups*, J. Analyse Math. 47 (1986), 180–192,
  Lemma 5.4(iii) and its proof (pp. 189–190).
