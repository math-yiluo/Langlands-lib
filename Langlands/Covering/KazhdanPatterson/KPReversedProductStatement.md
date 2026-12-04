# Products in the reversed order and induction from the opposite parabolic

This file states two propositions and does not prove them. Together they
express Kaplan–Lapid–Zou Proposition 5.2(3): reversing the order of the
factors of a Bernstein–Zelevinsky product is the same as inducing the
original tensor from the opposite parabolic,
\[
(\pi_k\times\cdots\times\pi_1)_\omega
\;\cong\; i_{w_0(\beta)}\bigl({}^{w_0}(\pi_1\otimes\cdots\otimes\pi_k)_\omega\bigr)
\;\cong\; \bar i_\beta\bigl((\pi_1\otimes\cdots\otimes\pi_k)_\omega\bigr).
\]
Here \(\beta\) is the block shape \(B\) with sizes \((r_1,\dots,r_k)\),
\(w_0(\beta)=(r_k,\dots,r_1)\) is the reversed shape `B.reverse`, and
\(\bar i_\beta\) is normalized induction along the parabolic opposite to
the standard parabolic of \(\beta\).

## The opposite parabolic as a conjugate of a standard parabolic

`KPOppositeInductionReversalStatement` is the second isomorphism of (5.2).
It is stated for an arbitrary cover of \(\mathrm{GL}_r(F)\) by
\(\mu_n(F)\), given by a central cocycle with local splitting data, where
\(n\cdot 1_F\ne 0\), and for a faithful genuine coefficient character.
Let \(g\) be an element of the cover projecting to `B.reverseMatrix F`,
the block reversal matrix of \(B\). Conjugation by \(g\) carries the
covered Levi of `B.reverse` onto the covered Levi of \(B\); the hypothesis
`hgM` records this membership relation in the form used by
`conjugationFunctor`. Let \(A'\) be a genuine smooth representation of
the covered Levi of `B.reverse` and \(A\) one of the covered Levi of \(B\),
and suppose \(A\) is isomorphic to the conjugate
\(x\mapsto A'(g^{-1}xg)\). The proposition says that the normalized
induction of \(A'\) along the standard parabolic of `B.reverse`
(`kpNormalizedInduction`) is isomorphic to the normalized induction of
\(A\) along the opposite parabolic of \(B\)
(`kpOppositeNormalizedInduction`).

No irreducibility or admissibility is assumed. Kaplan, Lapid and Zou
derive the isomorphism from \(P_\beta^-=w_0P_{w_0(\beta)}w_0^{-1}\). The
module `KPCoverParabolicReversal` proves the corresponding relations in the
cover. `kpReverseLevi_mem_iff` gives the relation for the Levi preimages,
which supplies `hgM`, and `kpParabolic_reversal_conjugation` and
`kpRadical_reversal_conjugation` give it for the parabolics and their
lifted unipotent radicals. The normalizations agree because conjugation
by \(g\) carries the modulus character of the standard parabolic of
`B.reverse` to that of the opposite parabolic of \(B\).

## Products of irreducible representations of the Kazhdan–Patterson covers

`KPReversedProductStatement` states Proposition 5.2(3) for the family of
covers used by `KPTwoSegmentProductStatement`. For each \(s\), \(G_s\) is
the degree-\(n\) cover of \(\mathrm{GL}_s(F)\) defined by the Steinberg
pushout of parameter zero twisted by the determinant twist with parameter
\(c\). The Hilbert pairing is either the norm residue pairing or its
inverse. Let \(\pi_1,\dots,\pi_k\) be irreducible genuine representations of
the covers of the blocks of a nonempty block shape \(B\) of \(r\), and let
\(\omega\) be a character of the centre of the cover of
\(\mathrm{GL}_r(F)\). Let \(\tau\) be a metaplectic tensor product of
\((\pi_1,\dots,\pi_k)\) on the covered Levi of \(B\), in the sense of
`IsGenuineMetaplecticTensorProduct`, for the comparison \(m\) and the
character \(\omega\). Let \(\tau'\) be one of the reversed family
\((\pi_k,\dots,\pi_1)\) on the covered Levi of `B.reverse`, for a
comparison \(m'\) and the same \(\omega\). The proposition has two
conclusions.

- For every lift \(g\) of `B.reverseMatrix F`, \(\tau\) is isomorphic to
  the conjugate \(x\mapsto\tau'(g^{-1}xg)\). This is the identification
  of \({}^{w_0}(\pi_1\otimes\cdots\otimes\pi_k)_\omega\) with
  \((\pi_k\otimes\cdots\otimes\pi_1)_\omega\), which Kaplan, Lapid and Zou
  take from their Proposition 4.13 for the longest Weyl element. It gives
  the first isomorphism of (5.2).
- The product \((\pi_k\times\cdots\times\pi_1)_\omega\), the normalized
  induction of \(\tau'\) along the standard parabolic of `B.reverse`, is
  isomorphic to the normalized induction of \(\tau\) along the parabolic
  opposite to the standard parabolic of \(B\).

The paper states (5.2) for arbitrary genuine smooth \(\pi_i\) with
compatible central characters. The Library's predicate
`IsGenuineMetaplecticTensorProduct` includes the irreducibility of
\(\tau\), so this proposition is stated for irreducible \(\pi_i\). The second conclusion follows from the first and
`KPOppositeInductionReversalStatement`, applied to any lift of the block
reversal matrix. Such a lift exists because the projection of the cover
is surjective.

## Related results

- `KPTwoBlockWeylConjugateStatement` is Kaplan–Lapid–Zou Proposition 4.13
  for two blocks of equal size. For two equal blocks the reversal matrix
  exchanges the blocks, and that statement gives a conjugate realization
  with the factors exchanged.
- `isGenuineMetaplecticTensorProduct_uniformReverse` in the module
  `KPUniformTensorReversal` proves, for block shapes whose blocks all have
  the same size, that conjugating a metaplectic tensor product by a lift
  of the block reversal matrix gives a metaplectic tensor product of the
  reversed family, for any block comparison and the same central
  character.
- `KPTwoBlockSwapIrreducibilityStatement` in the module
  `KPTwoCuspidalProductInputStatements` is the consequence of Proposition
  5.2(3) and (5) for two irreducible quasicuspidal factors of equal size.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group over
  a non-archimedean local field*, Representation Theory 27 (2023),
  §4.2 Proposition 4.13 (p. 1067) and §5.2 Proposition 5.2(3) with its
  proof (p. 1069).
  [Journal article](https://doi.org/10.1090/ert/659)
