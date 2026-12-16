# A matching Weyl index for every size-preserving block order

`datumMatchingIndex` constructs the converse to `exists_datumBlockNormalizer` in `GeneralLinearResidualDatumWeylIndex`. For a block shape $B$ and a permutation $\tau$ with $B_{\tau(i)}=B_i$, it gives the class of `datumBlockNormalizer B F τ` as a self-matching Weyl index of the standard parabolic of shape $B$.

The construction uses a more general identity. Write $T=B.\mathrm{permute}(\tau)$ for the shape whose block in position $i$ is the original block $\tau(i)$. `datumBlockNormalizer_matches` says that the inverse Weyl class takes the simple Levi roots for $T$ onto those for $B$. It does not require the sizes to be invariant.

Indeed, in the coordinates of `BlockShape.index`, two successive entries inside one block differ by one in their offsets. The inverse coordinate permutation preserves these offsets inside the corresponding block of $B$. Thus each directed internal edge of $T$ goes to a directed internal edge of $B$. The character lattice action of the permutation matrix gives inclusion of the two sets of simple roots. Both have cardinality $n-B.\mathrm{length}$ by `BlockShape.uncuts_card`, so the inclusion is equality. Size invariance gives $T=B$ and specializes this equality to the self-matching condition.
