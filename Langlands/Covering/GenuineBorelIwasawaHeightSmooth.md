# Smooth logarithmic Iwasawa heights on archimedean slices

The module works over a number field \(K\). For \(g \in \mathrm{GL}_r(\mathbb A_K)\), write
\(t_j(g)\) for the \(j\)-th diagonal entry in an Iwasawa factorization, so that
`iwasawaNorm K r j g` is its idele norm. The results concern the logarithms of
these positive norms.

`blockDeterminantNorm_singletons` identifies the determinant of a singleton
Levi block with the corresponding diagonal entry under the idele norm.
`height_parabolicBlockCharacter_singletons` uses this calculation on a
parabolic–compact factorization to identify the group-scheme Iwasawa height
paired with the \(j\)-th diagonal character with \(\log\|t_j(g)\|\).

For each fixed finite component \(b\),
`log_iwasawaNorm_pair_mem_smoothFunctions` applies
`hasSmoothHeightPairings_blockParabolic` to that character and transfers
smoothness to the archimedean matrix group. Taking real parts and assembling the
coordinates gives `contMDiff_log_iwasawaNorm_slice`.
`iwasawaHeightShiftProfile_mem_smoothFunctions` then proves smoothness of every
smooth profile of
\[
  x \longmapsto
  \bigl(\log\|t_j((x,b)a)\|-\log\|t_j(x,b)\|\bigr)_j
\]
for a fixed adelic matrix \(a\). Indeed, translation replaces \(b\) by the
product with the finite component of \(a\) and composes the archimedean variable
with smooth right multiplication. This is a specialization of the block
parabolic smooth-height theorem to singleton blocks.
