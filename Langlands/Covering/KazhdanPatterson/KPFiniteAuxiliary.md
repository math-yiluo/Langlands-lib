# Auxiliary components at tame finite places

`KPFiniteAuxiliaryStatement` concerns the adelic data `C` of a degree $n>1$
cover of $\mathrm{GL}_{r+1}$ and a finite place $v$ of the number field $K$
with $|n|_v=1$. For every choice of Haar measure on $K_v^\times$ it gives a
component `t` of `C` at $v$. Its linear representation is smooth, irreducible,
square-integrable and supercuspidal. Its scalar character is smooth and unitary
and is trivial on the $n$th roots of unity. There is a Haar measure on the
covering centre such that for any two auxiliary-place flags one can take a
`KPComparisonPair` for these central measures and this scalar character. The
linear test has nonzero trace on `t.π` for every group Haar measure.

This is a local consequence of the affine comparison construction and spectral
nonvanishing. In `kpFiniteAuxiliary_abs` the norm on the completion shows that
$n$ is a valuation unit, so the residue-normalized absolute value is one as
well. `kpFiniteAuxiliary` takes a local splitting from `C`. It computes the
diagonal of the twisted cocycle by identifying its values with those of the
finite-place cocycle and applying `kpFinitePlaceLocalCocycle_diagonal`. Thus
`kpAffineComparisonPair` supplies a pair of functions with the selector
property. `kpAuxiliaryTrace` gives the representation and its scalar character
from the linear function. The matching assertion holds for this character
by openness of its kernel, with the coefficient character induced by `C`.
