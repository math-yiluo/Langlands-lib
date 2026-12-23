# Opposite quotient coordinates and adjointness

This module derives adjointness along the imaginary axis for the two continued integrals in a same-Levi step of [AGIKMS, Appendix A.6, p. 151](https://arxiv.org/abs/2410.13504v3). The parabolic pair in the wall Levi and the map into the ambient group are given by `OppositeChart`. The Weyl representative is $1$.

For the radical $N$ in the chart, `forwardClass` and `backwardClass` take $n\in N$ to the quotient classes of $\iota(n)$ and $\iota(\theta n)$ respectively. `Coordinates` requires both maps to be onto and to push the same measure on $N$ to the two specified quotient measures. It also requires $\iota$ to commute with the Cartan involutions on $N$.

The lemma `cartan_radical` sends the radical of any parabolic into the opposite radical under the Cartan involution. It suffices to check exponential generators. The Cartan image of $\exp Y$ is the inverse of $\exp(Y^\dagger)$, and the dagger image of the nilradical belongs to the opposite nilradical by the calculation in `OppositeRadicalGrowth`. Applying this to the two representatives of a chart point proves `Coordinates.opposite` and `Coordinates.opposite_reverse` by surjectivity.

Take unitary inducing data, a Haar measure on $N$ with its Borel structure, and two continuations on a `CommonLine`. On the simultaneous open convergence region, `Coordinates.reflected` pulls the two quotient integrals back along the coordinate maps. The estimated integral formulas of `radicalIntegral_of_realizes` apply to both, since `returning_apply` preserves section values. The parameter identity of the line gives exactly the reflection required by `OppositeChart.paired`.

Assume in addition the Borel structures, finiteness on compact sets and measure laws on both quotients, with both heights along the corresponding wall directions. `CommonLine.overlap` then supplies an open starting region. The scalar meromorphic identity argument of `CurveRegularity.adjointAlong` gives `Coordinates.adjoint` along the punctured vertical line at every imaginary parameter. This argument assumes the stated geometric and measure conditions and uses no product formula for intertwiners.
