# Signed long representatives at two adjacent blocks

The two-block comparison in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§2.2, Lemma 2.2.1, motivates isolating two adjacent blocks in a larger
Jacquet integral. The following coordinate identities are derived from the
block and Tits lift conventions in the Library. They concern the representatives
and characters in this reduction. They make no assertion about measures or
convergence of the integrals.

## The inclusion and the two factorizations

Let \(F\) be a `PadicField`, let \(B\) be a block shape of rank \(N\), and
take consecutive labels \(i,j\) in that order. Write \(d=B_i+B_j\),
\(Q=(B_i,B_j)\), and let \(D\) be the shape obtained by merging the pair.
Use \(B'\) and \(Q'\) for the shapes with the two blocks exchanged.
The merged slot in \(D\) determines an increasing embedding
\(\kappa:\operatorname{Fin} d\hookrightarrow\operatorname{Fin} N\).
The map \(I=\texttt{adjacentPairEmbedding}\) puts the input matrix in the
square indexed by \(\kappa\) and has the entries of the identity elsewhere.
The proofs of `pairWindow_entry` and `pairWindow_entry_outside` evaluate
the Levi embedding, using `pairWindow_range` to recognize the merged slot.

For a shape \(C\), write \(p_C\) for `C.reversePermutation.symm` and
\(L_C\) for `long F C`, the Tits lift of \(p_C\). The map
`pairWindowUpper` is the homomorphism of upper unipotent groups
\[
  U_d(F)\longrightarrow U_N(F),\qquad x\longmapsto L_D I(x)L_D^{-1}.
\]
The same \(D\) and the same \(I\) serve in both identities
\[
  L_B=L_D I(L_Q),\qquad L_{B'}=L_D I(L_{Q'}).
\]
These are `pairWindow_long` and `pairWindow_long_swap`.

## Permutations and signs

Extend a permutation \(\sigma\) of the pair coordinates by the identity
off the image of \(\kappa\), obtaining \(\widetilde\sigma\) via
`Equiv.Perm.viaFintypeEmbedding`. This permutation preserves every
\(D\)-block. Any two coordinates whose relative order changes under it
must both lie in the merged slot. Within that slot the order comparison is
the one for \(\sigma\), since \(\kappa\) is strictly increasing.

Block reversal changes the relative order of two coordinates exactly when
their block labels differ. To prove \(p_B=p_D\widetilde{p_Q}\),
`pairWindow_perm` compares the reversed pairs. Within the merged slot,
the two labels of \(Q\) correspond to \(i,j\), and the outer reversal
preserves relative order. For any other pair, collapsing the adjacent
labels preserves the test for equality of labels, and the inner permutation
preserves relative order. This determines the permutation because composing
one of two permutations with the inverse of the other gives a strictly
increasing self-map of a finite chain when their reversed pairs agree.
`pairWindow_perm_swap` applies this result to \(B'\), identifies its merge
with \(D\), and transports the pair coordinates along the equality of ranks
and the identification with \(Q'\).

For arbitrary \(\sigma\), the reversed pairs of \(\widetilde\sigma\) are
disjoint from those reversed by \(p_D\) after applying
\(\widetilde\sigma\). The former have both coordinates in the merged slot,
whereas the latter have distinct \(D\)-labels. The counting formula
`card_reversedPairs_mul_add` therefore gives
\[
  \ell(p_D\widetilde\sigma)=\ell(p_D)+\ell(\widetilde\sigma)
\]
in `pairWindow_length_via`, with \(\ell\) the ordinary inversion count.

In column \(b\) the signed lift of \(\sigma\) has its nonzero entry in row
\(\sigma(b)\), with sign \((-1)^{e_\sigma(b)}\), where \(e_\sigma(b)\)
counts \(c>b\) with \(\sigma(c)<\sigma(b)\). The map \(c\mapsto\kappa(c)\)
bijects the sets counted for \(b\) and \(\kappa(b)\). Outside the slot the
extended permutation has exponent zero. Entry comparison thus identifies
the lift of \(\widetilde\sigma\) with \(I\) of the lift of \(\sigma\)
in `pairWindow_titsLift`. Applying multiplicativity of the Tits lift for
length-additive products gives the two displayed factorizations without
an extra diagonal factor.

## Restriction of the Whittaker character

The sign diagonal of \(L_D\) is constant on each \(D\)-block. Its two
signs cancel in conjugation on each diagonal block of \(I(h)\), and the
off-block entries vanish. Thus `pairWindow_conj` reduces conjugation to
the permutation matrix of \(p_D\) for every \(h\in\mathrm{GL}_d(F)\).
By `pairWindow_reverse_val`, the index \(p_D(\kappa(a))\) has value
\(s+a\), where \(s\) is the offset of the merged block in the reversed
shape. This translation preserves both order and adjacency.
`pairWindow_conj_mem` checks the lower entries and diagonal, giving the
codomain restriction used in `pairWindowUpper`.

For any additive character \(\psi:F\to\mathbb C\), write \(\chi_n\) for
`entrywiseCharacter ψ n`. The identity `entrywiseCharacter_pairWindowUpper`
is
\[
  \chi_N(L_D I(x)L_D^{-1})=\chi_d(x) \qquad (x\in U_d(F)).
\]
The proof `pairWindow_character` reindexes both indices in the product
defining the character by \(p_D\). If either index is outside the slot,
any contributing entry is off the diagonal and hence zero, giving the
factor \(\psi(0)=1\). Restricting both products along \(\kappa\) leaves
exactly the consecutive entries of \(x\), each once, by the translation
formula. This proves the identity on the whole pair upper unipotent group.
