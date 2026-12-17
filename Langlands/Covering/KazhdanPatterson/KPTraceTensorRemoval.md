# Removing rational classes from a pair of adelic tensors

`KPTraceCoverData.tensorRemoval` proves `TensorRemovalStatement` for a cover
of positive rank. Take two families of factors satisfying `kpTraceTensorFactors`
and suppose their normalized adelic tests have compact support. At a finite
place $w$, suppose the $n$-th powers on the nonzero set of the linear factor
and the projections on the nonzero set of the cover factor are regular
semisimple. Fix a finite place $v$ and a component there.

There is a common removal set $U$ at $v$. In `kpTraceTensorCutAt` one
replaces the two factors at $v$ by zero wherever the linear $n$-th power
or the covering projection, respectively, belongs to $U$, keeping all other
values and factors. For any resulting families satisfying the tensor factor
conditions, the new adelic tests satisfy `kpTracePowerSupport` with exponents
$n$ and $1$. Thus a rational class meeting the new nonzero set up to
conjugation and central translation has regular elliptic $n$-th power on
the linear side and is regular elliptic on the covering side.

## Proof

This is an application of `kpTracePowerSupport_pair` to restricted tensors.
`kpTraceTensorFactors.supportAt` first gives the required adelic regularity
at $w$. For the modified families it also shows that a nonzero adelic value
avoids $U$ at $v$. Finite coordinates are constant along the positive split
central direction after projection. Thus at such a value the old and new
integrands agree on the entire fibre of the split average. The proof of
`kpTraceTensorCutAt.assemble` compares their products factor by factor,
using a lift to the restricted product for the covering integral. This gives
both support inclusions required by `kpTracePowerSupport_pair`.
