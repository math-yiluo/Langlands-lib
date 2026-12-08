# Regularity of a determinant-twisted restriction to one Levi block

Let \(D\) be a block shape of \(\mathrm{GL}_N\) over a number field \(F\).
For a block \(i\) of size \(d\), write \(\iota\) for the single-block
embedding of \(\mathrm{GL}_d\) into \(\mathrm{GL}_N\). It places the input
matrix in block \(i\) and uses the identity on the other blocks.
For a complex-valued adelic function \(\phi\), a Hecke character \(\chi\),
and \(k\in\mathrm{GL}_N(\mathbb A_F)\),
`twistedBlockRestriction D i χ φ k` is the function
\[
x\longmapsto \chi(\det x)\,\phi(\iota(x)k).
\]
The restriction is used in the compact picture for induction in stages
along adjacent blocks. The regularity facts below follow from the
single-block embedding and the determinant multiplier.

`map_blockShapeSingleEmbedding` checks the embedding entrywise. A ring
homomorphism acts on entries inside the selected block and preserves
the identity entries elsewhere. This gives compatibility with the
infinite and finite components of the adelic group.

- `twistedBlockRestriction_smooth` assumes smoothness of every archimedean
  slice of \(\phi\) and proves it for every slice of the restriction.
  In archimedean coordinates the embedding on matrices is the linear
  insertion of the selected block plus a constant matrix. The proof
  passes to the open set of invertible matrices, composes the ambient
  slice with the resulting smooth map and right translation, and uses
  `HeckeCharacter.contMDiff_adelicDeterminant_pair` for the multiplier.
- `twistedBlockRestriction_openSubgroup` assumes right invariance of
  \(\phi\) by an open subgroup \(J\) of the finite adelic group.
  The stabilizing subgroup for the restriction is the intersection of
  the preimage of \(J\) under \(d\mapsto k_f^{-1}\iota(d)k_f\) with
  `HeckeCharacter.heckeFiniteDeterminantKernel`. The embedding and
  conjugation are continuous. `AdelicGL.finite_conjugation` moves
  the embedded translation past \(k\), and the determinant character
  is trivial on the kernel.
- `twistedBlockRestriction_compactFinite` assumes \(k\) is in the ambient
  standard maximal compact subgroup and the corresponding right translates
  of \(\phi\) have finite-dimensional complex span. For a standard compact
  element \(c\) in the block group, its translate of the restriction is
  the restriction of the ambient translate by \(k^{-1}\iota(c)k\), scaled by
  \(\chi(\det c)\). The single-block embedding preserves the standard
  compact subgroup by `blockShapeSingleEmbedding_mem_standardCompact`.
  The proof includes the span of the block translates in the image of
  the ambient translate span under the complex-linear restriction map,
  with the fixed determinant multiplier included in that map.
