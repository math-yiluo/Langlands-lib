# Inputs to the irreducibility criterion for two cuspidal genuine representations

The propositions use the covers and topology of
`KPTwoCuspidalProductStatement`. Write \(G_s\) for the degree-\(n\) cover of
\(\mathrm{GL}_s(F)\) defined by the Steinberg pushout and the determinant
twist with parameter \(c\). Each product is the normalized induction of a
representation \(\tau\) of the covered Levi satisfying
`IsGenuineMetaplecticTensorProduct` for its block family, ambient central
character \(\omega\), and Levi comparison \(m\). Irreducibility refers to the
underlying smooth complex representation. The cuspidality hypotheses use
vanishing of the coinvariants for the lifted unipotent radicals of the
proper standard parabolics.

## Conjugation of the inducing data

- `KPTwoBlockCuspidalReducibilityStatement` is the maximal-Levi necessary
  condition used in the proof of Kaplan–Lapid–Zou Proposition 6.10(1).
  Reducibility forces the sizes of the two cuspidal blocks to be equal.
  Some ambient element \(g\) outside the covered Levi preserves it under
  conjugation, and a linear equivalence identifies \(\tau\) with
  \(x\mapsto \chi(x)\tau(gxg^{-1})\). Here \(\chi(x)=
  \prod_i|\det x_i|^{a_i}\), where \(x_i\) is the linear projection of \(x\)
  to block \(i\) and \(a_i\) is real. Renard VII.1.3 gives the linear
  maximal-Levi argument with a positive unramified character. For two
  general linear blocks its nontrivial self-association requires equal
  sizes, and the positive unramified character is a product of the
  determinant powers of the blocks.
- `KPTwoBlockWeylConjugateStatement` specializes Kaplan–Lapid–Zou
  Proposition 4.13 to two equal blocks. An outside normalizer element
  permutes the two blocks, up to conjugation within the covered Levi.
  Conjugating \(\tau\) by this element gives a realization with the factors
  exchanged and the same ambient central character. The conclusion
  expresses the conjugation by a linear equivalence intertwining
  \(x\mapsto\tau(gxg^{-1})\) and the exchanged realization.
- `KPMetaplecticTensorProductFactorsStatement` expresses recovery of the
  factors up to weak equivalence for any nonempty block shape. It compares
  two irreducible block families realized by the same \(\tau\), with
  possibly different comparisons and central characters. In
  Kaplan–Lapid–Zou §4.2, the equivalence on the covered determinant-power
  Levi recovers its block tensor constituents. The possible choices of
  block constituents form the Clifford-theory orbits from §3, and
  Definition 4.2 identifies the resulting block ambiguities with
  determinant-character twists of order dividing \(n\).

## Reducibility on a cuspidal line

- `KPTwoBlockSwapIrreducibilityStatement` expresses the consequence of
  Kaplan–Lapid–Zou Proposition 5.2(3) and (5) for irreducible
  quasicuspidal factors of equal size. The swapped product identifies with
  opposite parabolic induction, and ordinary and opposite induction have
  the same composition factors. The proposition compares realizations of
  the two orders for the same \(\omega\).
- `KPCuspidalSquareIrreducibilityStatement` says that every realization
  for the two factors \((\rho,\rho)\) induces irreducibly.
  Kaplan–Lapid–Zou deduce this from Theorem 6.2 in the first step of their
  proof of Proposition 6.10(2), by the argument of Savin
  Proposition 6.3 or Lapid–Mínguez Lemma A.5.
- `KPCuspidalReducibilityPointExistenceStatement` says that some positive
  \(s\) and some realization for \((\rho,\rho\nu^s)\) give a reducible
  product. Here \(\nu\) is the residue-normalized absolute value of the
  determinant pulled back to the cover. The second step in the proof of
  Kaplan–Lapid–Zou Proposition 6.10(2) uses Theorem 6.2 and the
  unitarizability argument of Zelevinsky §1.11.
- `KPCuspidalReducibilityPointUniquenessStatement` compares two positive
  parameters with reducible products for the same \(\rho\). The two
  realizations may use different comparisons and ambient central
  characters. The uniqueness argument in Kaplan–Lapid–Zou §7.1 after
  Proposition 7.2 uses the segment results and Lapid–Mínguez Lemma A.3.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group over
  a non-archimedean local field*, Representation Theory 27 (2023),
  §3, §4.1 Definition 4.2 (p. 1063), §4.2 Proposition 4.13 (p. 1067),
  Proposition 5.2(3) and (5) (p. 1069), Theorem 6.2,
  Proposition 6.10 and §7.1.
  [Journal article](https://doi.org/10.1090/ert/659)
- D. Renard, *Représentations des groupes réductifs p-adiques*, French
  edition of 9 July 2026, VII.1.3, pp. 224–226.
- E. Lapid and A. Mínguez, *On parabolic induction on inner forms of the
  general linear group over a non-archimedean local field*, Selecta
  Mathematica 22 (2016), Appendix A with M. Tadić, Lemmas A.3 and A.5.
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II.
  On irreducible representations of \(\mathrm{GL}(n)\)*, Annales
  scientifiques de l'École Normale Supérieure 13 (1980), §1.11,
  p. 175 (PDF p. 12).
