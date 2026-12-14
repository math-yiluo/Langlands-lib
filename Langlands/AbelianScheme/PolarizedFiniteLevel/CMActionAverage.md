# Averaging under a CM action

Let $A$ be an abelian scheme with a chosen dual over a quasi-separated base, and let $\rho$ be a rational action of a CM field $M$. Given a rational map $\lambda$ from $A$ to its dual and an orthogonal trace basis $(e_i)$ with positive weights $w_i$, `cmAverage` is the rational map
$$\mu=\sum_i w_i\,\rho(e_i)^\vee\lambda\rho(e_i).$$

`cmAverage_adjoint` proves that $\mu\rho(a)=\rho(\bar a)^\vee\mu$. Apply the bilinear identity of `CMTraceBasis.average` to $(x,y)\mapsto\rho(y)^\vee\lambda\rho(x)$, using contravariance of the rational dual map and associativity of composition.

Over an algebraically closed field, `cmAverage_isRationalPolarization` proves that a rational polarization yields a rational polarization. Every basis vector is nonzero and hence acts by a rational automorphism. The rational polarization laws give stability under these pullbacks and nonempty finite sums. Stability under a positive rational multiple follows by clearing its denominator and using the positive integral multiple of an actual polarization.

This construction derives an adjoint-compatible polarization from an arbitrary one by the positive trace pairing of the CM field.
