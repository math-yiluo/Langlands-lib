# Length of the Jacquet module of a metaplectic tensor product

`kpMetaplecticTensorJacquetLength` proves `KPMetaplecticTensorJacquetLengthStatement`.
It gives the length formula of Kaplan, Lapid and Zou, Proposition 5.1, for
a metaplectic tensor product of irreducible genuine representations. The
argument counts lengths by central coinduction from determinant-power tuples.

## The comparison on determinant-power tuples

Write \(L_B\) for the covered Levi of the original block shape \(B\) and
\(L\) for the covered Levi of the flattened refinement. Let \(Z_B\) and \(Z\)
be the copies of the ambient cover centre in those Levis. Write \(N_B\) for
the determinant-power subgroup of \(L_B\) and \(\widehat N\) for the product
of the determinant-power subgroups of the block covers. Let \(Q\) be the
subgroup of \(\widehat N\) in the product of the refined block Levis and
\(\phi\) the homomorphism `fineLeviPowerMap` from \(Q\) to \(L\).
In the product of the block covers, write \(\widehat Z\) for the product
of their centres. Set
\[
d=[L_B:Z_B N_B], \qquad
a=[\text{product of the block covers}:\widehat Z\widehat N].
\]
The fine index \([L:Z\phi(Q)]\) is \(d\) by
`index_sup_range_fineLeviPowerMap_eq`.

The proof uses the comparisons with cochain identically one supplied by
`kpHilbertFamilyBlockMapData`. The metaplectic tensor product predicate is
independent of this choice by `isGenuineMetaplecticTensorProduct_iff_of_comparison`.
These comparisons put the fine determinant-power subgroup in \(\phi(Q)\).
Consequently \(Z\phi(Q)\) contains the commutators and has finite index.
The torus law and the two Hilbert pairing identities from
`KPFiniteBlockComparisons` give the twist invariance used below.

Let \(X\) be the normalized relative Jacquet module of \(\tau\), and let
\(Y_i\) be the normalized Jacquet module of the \(i\)-th block representation.
Set \(Y=\boxtimes_i Y_i\). The coarse power comparison gives a positive
integer \(k\) with \(k^2=da\). Taking radical coinvariants with the matching
normalizing characters by `jacquetPowerEquiv` gives an equivalence on \(Q\)
\[
(X\circ\phi)^{\oplus k} \simeq (Y|_Q)^{\oplus d}.
\]

## Length after central coinduction

Let \(\Theta\) be `refinedPowerCentralCoinduction` for the character
induced by \(\omega\) on \(Z\). This extends a compatible action of \(Q\)
to \(Z\phi(Q)\) and coinduces to \(L\). Compatibility means that the
kernel of \(\phi\) acts trivially and the preimage of \(Z\) acts by the
prescribed scalars. The relative Jacquet normalization preserves those
scalars on \(X\). The displayed equivalence and projection to one copy
of \(Y|_Q\) transfer compatibility to \(Y|_Q\).

The character \(\omega\) restricts to the genuine coefficient character
because both characters act on the same nonzero vector of \(\tau\).
The twists of \(X\) by the characters trivial on \(Z\phi(Q)\) are
isomorphic to \(X\). The coinduction decomposition
`nonempty_centralCoind_comp_equiv_pi` therefore gives
\(\ell(\Theta(X\circ\phi))=d\,\ell(X)\).

Each \(Y_i\) has finite length by
`kpNormalizedJacquet_hasFiniteLength_of_isIrreducible`. Composition series
of the \(Y_i\) give the external tensor product filtration, with one
graded piece for every tuple of simple factors. Restricting the filtration
to \(Q\) gives the same graded pieces with restricted action. Compatibility
passes to the invariant subspaces and their quotients. The simple factors
of the \(Y_i\) are smooth and genuine, and have scalar action of their
ambient centres by the smooth central character theorem on the closed
covered Levis. For each graded piece, the refined coinduction length theorem
then gives a length whose square is \(da\), so its length is \(k\).

Exactness of \(\Theta\) gives additivity along the filtration, and the number
of tuples of simple factors is \(\prod_i\ell(Y_i)\). Thus
\(\ell(\Theta(Y|_Q))=k\prod_i\ell(Y_i)\). Applying \(\Theta\) to the power
equivalence gives \(kd\,\ell(X)=dk\prod_i\ell(Y_i)\), using that \(\Theta\)
commutes with finite products. Both \(k\) and \(d\) are positive finite
integers, so the two factors cancel in `ℕ∞`. This also covers a vanishing
block Jacquet module, when its composition series has no simple factors.

## Source

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
representations of metaplectic covers of the general linear group over
a non-archimedean local field*, Representation Theory 27 (2023),
Proposition 5.1 and §4.2, Lemma 4.5.
[Journal article](https://doi.org/10.1090/ert/659)
