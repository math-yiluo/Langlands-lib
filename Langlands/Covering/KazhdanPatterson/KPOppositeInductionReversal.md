# Induction from the reversed shape and from the opposite parabolic

This file proves `KPOppositeInductionReversalStatement`, the second
isomorphism in Kaplan–Lapid–Zou Proposition 5.2(3):
\[
i_{w_0(\beta)}(A') \;\cong\; \bar i_\beta(A)
\qquad\text{whenever}\qquad A \cong {}^{g}\!A',\quad {}^{g}\!A'(x)=A'(g^{-1}xg).
\]
Here \(\beta\) is a block shape \(B\) of \(r\), \(w_0(\beta)\) is the
reversed shape `B.reverse`, and \(g\) is an element of the cover projecting
to the block reversal matrix `B.reverseMatrix F`. The cover of
\(\mathrm{GL}_r(F)\) by \(\mu_n(F)\) is given by an arbitrary central
cocycle with local splitting data, and \(A\), \(A'\) are arbitrary genuine
smooth representations of the covered Levi subgroups of \(B\) and of
`B.reverse`. The theorem is `kpOppositeInductionReversal`.

## Source

Kaplan, Lapid and Zou deduce the isomorphism from the identity
\(P_\beta^- = w_0 P_{w_0(\beta)} w_0^{-1}\) of parabolic subgroups
(proof of Proposition 5.2, p. 1069): induction along a parabolic and along
its conjugate correspond under translation of induced functions by the
conjugating element. The Lean proof carries out this argument with the
parabolics, Levi subgroups and split unipotent radicals of the cover.

## The Lean proof

Write \(R\) for the covered standard parabolic triple of `B.reverse`
(`kpParabolicTriple`) and \(T\) for the covered opposite parabolic triple of
\(B\) (`kpOppositeParabolicTriple`). The proof composes four isomorphisms of
smooth representations of the cover and then lifts the composite to the
category of genuine representations with `ObjectProperty.isoMk`.

1. **From the cover functor to semidirect induction for \(R\).** The
   functor `kpNormalizedInduction` is induction for the triple \(R\) with
   the trivial radical character. The split radical of \(R\) is a limit of
   compact subgroups (`kpParabolic_radical_isLimitOfCompactSubgroups`),
   hence unimodular (`isUnimodularModulus_of_isLimitOfCompactSubgroups`).
   Under these two conditions `ClosedSemidirect.Character.normalizedInductionIso`
   identifies this induction of \(A'\) with the normalized parabolic
   induction `Aubert.General.normalizedInductionFunctor` of the semidirect
   decomposition of \(R\). The isomorphism is the identity on induced
   functions.
2. **Translation by \(g\).** `inductionConjugationIsoApp` gives the
   isomorphism \(f \mapsto f(g^{-1}\,\cdot\,)\) from the normalized
   induction of \(A'\) along \(R\) to the normalized induction of the
   conjugate \({}^{g}\!A'\) along \(T\). Its three hypotheses are that
   conjugation by \(g\) matches the parabolics, the Levi subgroups and the
   radicals of \(T\) and \(R\):
   - for the parabolics, `kpReverse_conj_mem_oppositeParabolic_iff`;
   - for the Levi subgroups, the hypothesis `hgM` of the statement;
   - for the radicals, `kpRadical_reversal_conjugation` applied to
     \(g^{-1}xg\). That lemma gives
     \(g^{-1}xg \in U_R \iff g(g^{-1}xg)g^{-1} \in U_T\), and the right side
     is \(x \in U_T\).

   The modulus characters agree under the conjugation. This is part of
   `inductionConjugationIsoApp`, through `inducingRepresentation_conj`.
3. **Replacing the conjugate by \(A\).** Applying the induction functor of
   \(T\) to the inverse of the given isomorphism \(A \cong {}^{g}\!A'\)
   gives an isomorphism from the induction of \({}^{g}\!A'\) along \(T\) to
   the induction of \(A\) along \(T\).
4. **Back to the cover functor for \(T\).** The split opposite radical is a
   limit of compact subgroups
   (`kpOppositeParabolic_radical_isLimitOfCompactSubgroups`), hence
   unimodular. `normalizedInductionIso`, applied to \(T\) and \(A\) and
   inverted, identifies the semidirect normalized induction of \(A\) along
   \(T\) with `kpOppositeNormalizedInduction` of \(A\).

The same chain of the first three isomorphisms appears in the proof of
`kpNormalizedJacquet_detects_reversedInduction_image` in the module
`KPReversedInductionQuotient`.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group over
  a non-archimedean local field*, Representation Theory 27 (2023),
  §5.2 Proposition 5.2(3) and its proof (p. 1069).
  [Journal article](https://doi.org/10.1090/ert/659)
