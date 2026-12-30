# Compact bounds for Cartan saturations

`cartanSaturation` proves [the compact volume estimate](CartanSaturation.md).
Fix a characteristic-zero nonarchimedean local field $F$. For an abelian
subspace $T$ of a Lie algebra $L$, write $\operatorname{sat}(B)$ for the
union of the images of $B\subseteq T$ under Lie automorphisms of $L$ fixing
its centre pointwise. The local and compact estimates both have the form

$$
\mu(K\cap\operatorname{sat}(B))\le C\,\delta\,\nu(B).
$$

Here $\mu,\nu$ are additive Haar measures on $L,T$. The same finite
constant must work for all open $B$ on which the adjoint kernel is $T$
and the half-discriminant has constant positive value $\delta$.

## Induction on the dimension of the algebra

`compactBound_of_finrank` proves `CartanSaturation.CompactBound F L`
by strong induction on $\dim_F L$, allowing every algebra of that
dimension whose radical is its centre. This generality allows the two
dimension drops below.

If the centre is nonzero, [centre descent](CartanSaturationCenterProof.md)
reduces the estimate to compact estimates for smaller Killing algebras.
Their radical is zero, so it is contained in the centre. The reverse
inclusion holds for every Lie algebra, giving the induction hypothesis.

If the centre is zero, so is the radical. Thus $L$ is Killing. At a
point with nonnilpotent adjoint, [descent to a proper centralizer](CartanSaturationNonNilpotentProof.md)
uses the induction hypothesis for smaller algebras with central radical
and the [transverse chart](CartanSliceChartProof.md) to give the estimate
on a neighbourhood. Taking the full adjoint range for the orbit directions
in the same chart gives `SliceChart` for each complement. This supplies
the chart needed by [nilpotent descent](CartanSaturationNilpotentProof.md).
Together with `LieTrace.normalSlice` and `LieTrace.integralSl2Weights`,
it extends the local estimate to every point, including zero. Nilpotent
descent also covers the zero-dimensional algebra.

## Passing from neighbourhoods to a compact set

`bound_of_local` applies compact induction. The empty set has constant
zero. Restricting a set preserves its constant by monotonicity, and the
union of two sets admits the sum of their constants by subadditivity.
The neighbourhood estimates therefore give a single constant for a
compact $K$, still independent of $B$ and $\delta$.

Finally, a witness $y\in B$ for the saturation in the statement gives
a witness in the image of $B$ under the inclusion $T\to L$. Measure
monotonicity applies the compact estimate in this image formulation.
