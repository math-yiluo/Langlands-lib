# Centralizers for distinct orthogonal blocks

Let $V$ be the standard complex orthogonal space of dimension $2(m+1)$,
and let $\rho:\Gamma\to\mathrm O(V)$ be a homomorphism. An
`OrthogonalBlocks` presentation gives a linear equivalence
$$ V\simeq\prod_{i\in I}\mathbf C^{d_i} $$
intertwining $\rho$ with the specified column actions `columnRep`.
The index type is finite, $d_i>0$, and the actions are irreducible and
pairwise inequivalent. Each block satisfies `Parameter.HasParity` for the
untwisted datum and sign $+1$, so it admits a nondegenerate invariant
symmetric form. No isometry condition on the displayed equivalence is
assumed. The associated `Packet.GoodFamily` has the same dimensions and
equality as its equivalence relation.

`OrthogonalBlockCentralizerStatement` asserts that both full and special
centralizers are finite and that `SignDescription` holds. In the notation
of `Langlands.Endoscopy.Packet.Occurrence` the group $A=(\mathbf Z/2)^I$
identifies with the full centralizer. The image of $a\in A$ acts on block
$i$ by $(-1)^{a_i}$. Its component in $\mathbf Z^\times$ is
$$ (-1)^{\sum_i a_i d_i}. $$
Thus `family.plus` detects the special subgroup, and outer stability is
equivalent to the existence of an odd-dimensional block. The element $z$
with all coordinates one acts by $-1$ on $V$ and has trivial determinant.
The submodule of relations between isomorphic occurrences is zero.
The central scalar has not been divided out in this description.

This is the multiplicity-free, good orthogonal case of the centralizer
calculation in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §1.5, p. 20,
and Appendix E.1, pp. 195–197. Indeed, an off-diagonal pairing would
intertwine one block with the dual of another, which is isomorphic to
that other block by good parity. Thus the blocks are orthogonal and the
form is nondegenerate on each. Schur's lemma forces a commuting operator
to act by scalars, and preservation of the form forces each scalar to be
a sign. The determinant on a block is its sign raised to the dimension
of that block. The statement requires the decomposition as input and
does not identify all discrete parameters with such presentations.
