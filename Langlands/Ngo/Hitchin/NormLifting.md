# Lifting through a homomorphism splitting up to multiplication

The norm and the map of relations in the calculation of Picard components
in Ngô, *Fibration de Hitchin et endoscopie*, Lemma 6.6 (pp. 30–32),
lead to the following general smoothness criterion. This is a derived
argument for the group models used in the proof of Proposition 4.10.3 of
*Le lemme fondamental pour les algèbres de Lie* (pp. 72–73).

Let $q:K\to J$ and $i:J\to K$ be homomorphisms of commutative group
schemes over $S$, with $q i=[n]$ and $n$ invertible on $S$. If $K$ is
smooth and $J$ affine and locally of finite type over $S$,
`smooth_of_nsmul` proves that $q$ is smooth. There is no surjectivity
claim.

## Detecting smoothness over the base

`LiftsTests` tests commutative squares with the closed immersion from an
algebra modulo a square-zero ideal, over an affine open of $S$.
`smooth_of_liftsTests` assumes local finite presentation. It chooses affine
charts in the target and source over such an open. The construction
`chartMap` and `pt_comp` adapt the chart argument of
`Langlands.AbelianScheme.MultiplicationEtale` to a map between distinct
schemes. Restricting scalars turns a lifting problem for the map of chart
rings into one of the test squares. Its lift lands in the chosen source
chart because the thickening preserves the underlying range. Injectivity
of the chart point construction verifies both the target algebra structure
and reduction. This proves formal smoothness on those charts.
`smooth_of_test_points` specializes to the structure map.

## Correcting lifts

Smoothness of $K$ gives a lift $z$ of the source point. If $y$ is the
prescribed target point, the discrepancy $q(z)^{-1}y$ reduces to the
identity. `InfinitesimalKernel.exists_pow_eq` supplies an $n$-th root $r$
of that discrepancy which also reduces to the identity. Affineness gives
a chart for the entire preimage of the base open. The point $z i(r)$
then solves the lifting problem for $q$. Local finite presentation follows
from smoothness of the source and local finite type of the target over $S$.

For a smooth affine group, `lift_root` lifts a specified $n$-th root on
the reduction. It uses the same correction for the power map. Two solutions
differ by an infinitesimal element killed by $n$, hence coincide by
`InfinitesimalKernel.eq_one_of_pow_eq_one`.
