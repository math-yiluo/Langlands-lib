# Recovering the section value from the block swap source expansion

For a cuspidal pair of ranks $r+1$ and $t+1$, fix a finite set $S$ of
finite places and a point $g$ of $\mathrm{GL}_{r+t+2}(\mathbb A_F)$.
`swapInputSum` specializes the right side of `IsSwapSourceExpansion` to
the finite points `padicBlockSwapPoint v 0 g` for $v\in S$ and the
archimedean components of $g$. It retains the coefficient maps, the
finite and infinite vectors, and both flat transports from zero to zero.
This gives an input for comparison with an intertwining calculation
using the same expansion.

`IsSwapSourceExpansion.input` proves that the sum equals $\varphi(g)$
when $\varphi$ is a section spherical outside $S$, $g$ is integral
outside $S$, and the indicated expansion holds. The result allows
unequal block sizes and makes no regularity assumption on intertwining
operators.

## Derivation

The choice of arguments comes from the local coordinates in
`CuspidalPairEisensteinJointFactorization` and the definition of
`IsSwapSourceExpansion` in `GeneralLinearResidualDatumSourceExpansion`.
The base `blockSwapFiniteBase` retains the components of $w g$ outside
$S$ at finite places. Consequently the argument $b$ of the section on
the left of the specialized expansion can differ from $g$.

`section_blockSwapFiniteBase_input` compares $a=g^{-1}b$ component by
component. At infinity `jointInclusion_components_mul_ofFinite`
recovers the original components. At $v\in S$ the reindexing in
`blockSemilocal` cancels that in `padicBlockSwapPoint` and the zero
unipotent parameter gives the identity. Thus $a$ is trivial in these
components. At the other finite places $a_v=g_v^{-1}w_v g_v$ is
integral by `ArchimedeanJacquet.cutoffWeyl_mem` and integrality of
$g_v$. The section has an open level subgroup by finite smoothness.
`FiniteTranslation.mul_invariant_of_components` combines the level
condition at $S$ with sphericity elsewhere to give
$\varphi(ga)=\varphi(g)$. Substitution in the expansion proves the
formula.
