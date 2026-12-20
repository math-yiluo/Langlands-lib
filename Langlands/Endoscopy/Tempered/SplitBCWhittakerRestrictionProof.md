# The pinned character on a standard Levi of a split symplectic or odd orthogonal group

`Langlands.Endoscopy.Tempered.splitBCWhittakerRestriction` proves
[`SplitBCWhittakerRestrictionStatement`](SplitBCWhittakerRestrictionStatement.md).
Let \(G_n\) denote either \(\mathrm{Sp}_{2n}\) or split \(\mathrm{SO}_{2n+1}\)
over the given p-adic field. Write \(L=c.\mathrm{last}\), and for a cut
\(k\) write \(s_k=c.\mathrm{start}(k)\) and \(d_k=k-s_k\). The embedding
\(e\) comes from [`LeviBlocks.leviEquiv`](../Classical/SplitBCLeviProof.md).
Its underlying matrix is `leviHom` on the blocks \(a_k\) and the matrix
of \(h\in G_{n-L}\).

## The subgroup

`leviHom_mem_upper_iff` computes the preimage of the upper unitriangular
subgroup. The positions \(s_k+i\) in a GL block and \(L+x\) in the middle
block preserve order. Reading the entries at these positions shows that
upper unitriangularity of \(e(a,h)\) implies the same for every \(a_k\)
and for \(h\).

Conversely, entries with distinct cut labels vanish by `leviHom_zero`.
For equal labels, `cellPos_surjective` locates the row, and its label
places the column in the same block. In a GL block or the middle block,
the entries below the diagonal vanish by the corresponding hypothesis.
For a reflected block, `leviHom_rev_blockPos` identifies the entry at
the reflections of \(s_k+i,s_k+j\) with \((a_k^{-1})_{j,i}\). Below the
ambient diagonal one has \(i<j\) because reflection reverses order. This
entry therefore vanishes by closure of the upper unitriangular subgroup
under inversion. The three diagonal formulas give ones throughout.
Since `SplitBC.unipotent` is defined by pulling back upper unitriangular
membership, this proves the first clause of `IsBlockDatum`.

## The character

For any additive character \(\psi\), [`whittaker_val`](../Classical/SplitBCWhittakerProof.md)
and `char_sum` express the complex value of the ambient character as
\[
  \prod_{r=0}^{n-1}\psi\big(e(a,h)_{r,r+1}\big).
\]
Here `char_sum` applies the monoid homomorphism associated to \(\psi\)
to the sum written multiplicatively. `prod_rows` reindexes the product
using the bijection
\[
  \left(\coprod_{k\in c.\mathrm{ends}}[0,d_k)\right)\sqcup[0,n-L)
    \longrightarrow [0,n),\qquad
  (k,i)\mapsto s_k+i,\quad x\mapsto L+x
\]
of finite sets of integer indices. The GL blocks cover the rows below
\(L\) without overlap by `exists_blockPos` and `blockPos_injective`.

In `block_row`, if \(i+1<d_k\), the factor is \(\psi((a_k)_{i,i+1})\).
In the last row of the block, `cutLabel_lt_of_end` gives different
labels on either side of the cut. The entry is zero and its factor is
one. This matches the product over columns in
[`Whittaker.entrywiseCharacter_apply`](../../Representation/Whittaker/EntrywiseCharacter.md),
including when \(d_k=1\). The remaining adjacent pairs are shifted by
\(L\) in both indices. `leviHom_middlePos` identifies their product with
the pinned character of \(h\) by the same evaluation formula. `Units.ext`
thus gives the equality in \(\mathbb C^\times\)
\[
  \chi_n(e(a,h))=
  \left(\prod_k\mathtt{entrywiseCharacter}(\psi,d_k)(a_k)\right)
  \chi_{n-L}(h).
\]
Empty products cover the cases of no cuts and of residual rank zero.
The calculation also applies to the trivial additive character.
