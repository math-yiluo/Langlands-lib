# Prescribing the mass of the positive subgroup

`reductionHaar` proves [ReductionHaarStatement](ReductionHaar.md). Let $q$
be the residue cardinality and $d$ the dimension of the inertia fixed
subspace of the rational character space in the coordinates $e$. The
prescribed mass $m=q^{-d/2}$ is positive since $q>1$.

By [`torusPositive_properties`](TorusPositiveProof.md) the positive
subgroup $P$ is open and pro-$p$, hence compact. Its interior contains
the identity. With the rational point topology and Borel measurable
structure, $T(F)$ is a second countable locally compact Hausdorff group.
Mathlib's `haarMeasure` normalized at $P$ gives it mass one. Multiplication
by the finite positive scalar $m$ therefore gives a Haar measure with
mass $m$ on $P$. By `haarMeasure_unique`, every Haar measure is the
product of its mass on $P$ and the same normalized measure. This proves
uniqueness.

The common norm kernel $K$ contains $P$ and is compact by
`torusNormKernelCompactness`. Every compact subgroup $V$ lies in $K$ by
`compactSubgroup_le_rationalCommonNormKernel`. If $P\subseteq V$ then $V$
is open and `Haar.finiteIndex_subgroupOf_compact_open` gives finiteness
of $[V:P]$, hence positivity of `P.relIndex V`. Applying
`Haar.relIndex_mul_measure` and substituting the prescribed mass gives
$$
  \mu(V) = [V:P]\mu(P) = [V:P]q^{-d/2}.
$$
In particular this applies to $V=K$.
