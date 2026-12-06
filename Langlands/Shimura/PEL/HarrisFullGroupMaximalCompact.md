# Maximal compact subgroups adapted to the Harris compact factor

Let \(G\) be the Harris real similitude group with multiplier \(\nu\),
\(K_\infty\) the Harris centralizer and \(K_0=K_\infty\cap\ker\nu\).
`HarrisFullGroupMaximalCompactStatement` gives a maximal compact subgroup
\(K\) of \(G\) with \(K\cap\ker\nu=K\cap K_\infty=K_0\). This provides
a choice of compact for full-group trace realization on the entire real
group, including when negative multipliers occur. The module
`HarrisNormOneMaximalCompact` gives the analogous index-at-most-two
argument on the norm-one group \(G_1=\{|\nu|=1\}\). The present module works
directly on \(G\), the group on which `HarrisSplitCentreTraceTransfer`
poses full-group trace realization.

For an element \(g\) of a compact subgroup in the matrix model, the powers
and inverse powers of \(|\nu(g)|\) lie in the compact image of that subgroup
under the continuous absolute multiplier. `eq_one_of_pos_of_zpow_mem` gives
\(|\nu(g)|=1\). If a compact subgroup contains the matrix image of \(K_0\),
its intersection with the closed multiplier kernel is compact. The inducing
inclusion of the multiplier-one unitary group identifies that intersection
with a compact subgroup of the unitary group. Maximal compactness of
`harrisUnitaryCompact` in that group identifies the intersection with the
matrix image of \(K_0\).

If a compact overgroup of the matrix image of \(K_0\) contains an element
\(a\) of multiplier \(-1\), every compact group containing this overgroup
has the same multiplier-one subgroup. For any element \(g\) of multiplier
\(-1\) in the larger group, \(ga^{-1}\) belongs to that multiplier-one
subgroup. Thus \(g\) belongs to the original overgroup, proving it maximal.
If every compact overgroup of the matrix image of \(K_0\) has multiplier
one, the image of \(K_0\) itself is maximal.

The multiplicative homeomorphism of the real matrix chart preserves
the multiplier. It transports the maximal compact subgroup and its
multiplier-one subgroup to \(G\). Positivity of the multiplier on
\(K_\infty\) then gives \(K\cap K_\infty=K_0\).
`isFiniteVector_harrisCompactFactor_of_le` passes left finiteness of a
function on \(G\) from a subgroup containing \(K_0\) to \(K_0\) by inclusion
of orbit spans.
