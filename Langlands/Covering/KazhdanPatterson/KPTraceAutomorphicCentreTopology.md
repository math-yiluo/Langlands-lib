# Topology of the central character relations

This module verifies closedness, compactness of representatives and continuity
for the setting of `KPTraceAutomorphicKernel`. These are inputs to continuous
character extension. The proofs use the determinant norm, discreteness of the
rational linear group and compactness of the norm-one idele class group.

## Removing the positive scalar

For a number field $K$ of degree $d$, rank $r$ and covering degree $n$,
`positiveScalarParameter` applies the real power $1/(dnr)$ to the adelic
determinant norm. In the recovery formula we assume $r,n>0$. Write $d_+(t)$
for the idele of the positive real unit $t$. The determinant norm of
$d_+(t)^n I_r$ times a rational matrix is $t^{dnr}$, by the product formula
and `PositiveRealIdeles.absoluteValue_full`. The parameter thus recovers $t$.

Use the number field cover with the inverse place symbol convention on
Steinberg defects. Assume the local covers are Hausdorff topological groups,
their projections local homeomorphisms and their lifted levels open almost
everywhere. Let $P$ denote the covering projection, $L$ the scalar power map
and $\sigma$ a rational splitting. The lifted rational subgroup is discrete
by the continuous injection given by $P$ into the discrete rational linear
group, hence closed in the Hausdorff adelic cover.

For central $z$ let $t$ be the parameter evaluated at $P(z)$. Then $z$ is
in `automorphicCentre` precisely when $L(d_+(t))^{-1}z$ lies in the lifted
rational subgroup. Indeed, the central decomposition in
`exists_positiveReal_rational_of_mem_automorphic` gives the forward direction
by parameter recovery. The reverse uses membership of the lifted positive
scalars in the automorphic subgroup. This describes the automorphic centre
as a continuous preimage of a closed set.

## Representatives and continuity

For the homomorphism $j(\xi,x)=i(\xi)L(x)$ of `KPTraceIdeleKernel`, a compact
set of representatives modulo `automorphicCentre` is the product of the
finite coefficient group with a compact fundamental set for norm-one ideles.
Divide $x$ by a positive idele of the same norm, then multiply by a principal
idele to reach the fundamental set from
`NormOneIdeleClass.exists_isCompact_fundamentalSet`. Both adjustments map
into `automorphicCentre`. For the discrete topology on coefficients,
continuity of $j$ follows from continuity of $L$ and multiplication in the
adelic cover. The continuity assertion requires no Hausdorff hypothesis on
the local covers.
