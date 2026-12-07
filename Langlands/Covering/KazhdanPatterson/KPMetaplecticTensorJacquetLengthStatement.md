# Lengths of Jacquet modules of metaplectic tensor products

This file states one proposition and does not prove it.
`KPMetaplecticTensorJacquetLengthStatement` says that the length of a
normalized Jacquet module of a metaplectic tensor product of irreducible
genuine representations is the product of the lengths of the normalized
Jacquet modules of the factors:
\[
\ell\bigl(r_{\delta}\bigl((\pi_1\otimes\cdots\otimes\pi_k)_\omega\bigr)\bigr)
\;=\;\prod_{i=1}^{k}\ell\bigl(r_{\delta_i}(\pi_i)\bigr),
\]
where \(\delta_i\) is a composition of the \(i\)-th block and \(\delta\) is
the composition obtained by putting them side by side.

## The statement

The parameter-\(c\) cover family is the one used in
`KPTwoSegmentProductStatement`. For each \(s\), \(G_s\) is the degree-\(n\)
cover of \(\mathrm{GL}_s(F)\) defined by the Steinberg pushout of parameter
zero twisted by the determinant twist with parameter \(c\), and the Hilbert
pairing is either the norm residue pairing or its inverse.

The data are:

- a nonempty block shape \(B\) of \(r\) with \(k\) blocks of sizes
  \(r_1,\dots,r_k\), and a refinement \(S\) of \(B\) (a `BlockRefinement`),
  which gives a block shape \(S_i\) of each \(r_i\);
- a comparison \(m\) (a `NormalizedTwoCocycle.MapData`) of the block Levi
  cocycle of \(B\) with the cover \(G_r\) over the block Levi embedding;
- genuine representations \(\pi_1,\dots,\pi_k\) of \(G_{r_1},\dots,G_{r_k}\),
  each irreducible;
- a character \(\omega\) of the centre of the cover \(G_r\);
- a genuine representation \(\tau\) of the covered Levi of \(B\) that is a
  metaplectic tensor product of \((\pi_1,\dots,\pi_k)\) for \(m\) and
  \(\omega\), in the sense of `IsGenuineMetaplecticTensorProduct`.

The left side is the length of the normalized Jacquet module of \(\tau\)
along the refinement, `refinedCoveredFineJacquetFunctor B S (G r) (D r) hn`:
the Jacquet module for the standard parabolic subgroup of the covered Levi
of \(B\) whose Levi subgroup is the fine Levi of the flattened refinement.
The right side is the product over the blocks of the lengths of the
normalized Jacquet modules `kpNormalizedJacquet` of \(\pi_i\) along the
standard parabolic subgroup of \(S_i\). Lengths are `repLength`, the length
of the module over the group algebra, with values in `ℕ∞` (the value `⊤`
means infinite length); the product is taken in `ℕ∞`.

The predicate `IsGenuineMetaplecticTensorProduct` asks that \(\tau\) be
irreducible but asks nothing of the \(\pi_i\). The statement therefore
assumes that every \(\pi_i\) is irreducible, as the source does. Without
this assumption the formula fails. For example, if \(\pi_1\) is the direct
sum of two irreducible representations, \(\tau\) can be built from one of
them, and then the right side also counts the other one.

## Relation to the source

Kaplan, Lapid and Zou, Proposition 5.1, compares Jacquet functors with the
metaplectic tensor product functors. Fix a composition \(\beta\) of \(r\)
and compositions \(\delta\prec\gamma\prec\beta\). The proposition gives an
equivalence of functors
\[
r_{\gamma,\delta}\circ T^{\omega}_{\gamma,\beta,\omega^\beta}
\;\simeq\;T^{\omega}_{\delta,\beta,\omega^\beta}\circ r^{\beta}_{\gamma,\delta}.
\]
Here \(T_{\gamma,\beta,\omega^\beta}\) takes genuine representations of
the product of the covered Levi subgroups of the blocks, with central
characters \(\omega^\beta=\omega_1\otimes\cdots\otimes\omega_k\), to
genuine representations of the covered Levi of \(\gamma\) in \(G_r\).
Take \(\gamma=\beta\). Then
\(T_{\beta,\beta}(\pi_1\otimes\cdots\otimes\pi_k)\) is the metaplectic
tensor product \((\pi_1\otimes\cdots\otimes\pi_k)_\omega\), and
\(r^{\beta}_{\beta,\delta}(\pi_1\otimes\cdots\otimes\pi_k)\) is the
external tensor product of the Jacquet modules \(r_{\delta_i}(\pi_i)\).

The proof of Proposition 5.1 writes \(T_{\delta,\beta,\omega^\beta}\) as a
composite of three functors:

- a functor \(\mathrm{LR}\);
- the functor induced by a group isomorphism \(\iota\);
- a functor \(\mathrm{LI}\).

The functors \(\mathrm{LR}\) and \(\mathrm{LI}\) come from well-matched
special pairs (§4.2, Lemma 4.5), and \(\mathrm{LR}\) is the inverse of
\(\mathrm{LI}\). So \(T_{\delta,\beta,\omega^\beta}\) is an equivalence of
categories and preserves lengths. An external tensor product of
irreducible smooth representations of these groups is irreducible, since
Schur's lemma holds for them. Hence the length of an external tensor
product is the product of the lengths of its factors, and the formula
follows.

This file states this consequence of Proposition 5.1 for lengths. It does
not state the equivalence of functors itself.

The statement allows any comparison \(m\). Two comparisons differ by a
homomorphism from the block Levi subgroup to the \(n\)-th roots of unity.
Such a homomorphism factors through the determinants of the blocks. So
changing \(m\) twists the factors by characters \(\chi\circ\det\), which
are trivial on unipotent elements. These twists commute with the Jacquet
functors and do not change the lengths on either side.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group over
  a non-archimedean local field*, Representation Theory 27 (2023), §4.2
  (Lemma 4.5) and §5.1, Proposition 5.1 with its proof (p. 1068).
  [Journal article](https://doi.org/10.1090/ert/659)
