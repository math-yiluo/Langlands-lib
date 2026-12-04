# The all-root coefficient after integrating the split profiles

The module `Langlands.Global.AdelicIntegratedRelativeGammaContinuation` extends the
single-summand continuation of `Langlands.Global.AdelicRelativeGammaAllRootContinuation`
to an integrated family of split profiles that lie in one finite-dimensional space of
polynomial exponentials.

Let \(G\) be connected reductive over a field \(k\) with a maximal split torus \(T\), a
generic cocharacter \(\nu\) and relative root reflection data \(D\). Let \(J\subseteq K\)
be sets of simple roots, \(X=\mathbb R^{K\setminus J}\) the edge coordinates with Lebesgue
measure, \(v=\) `splitCoordinateVector J K`, \(c_\alpha\) the all-root cone direction of
\(\alpha\in K\setminus J\) (`coneEquiv (mixed_bijective …) univ (bvec α)`), and
\(\mathrm{pr}_I\) the projection `levelProjection` to the level of \(I\). Spectral parameters
are real-linear maps \(\omega:\mathfrak a_0\to\mathbb C\).

## Statement

`IntegratedRelativeGammaContinuationStatement`, proved as
`integratedRelativeGammaContinuation`. Let \(I\) be a finite type and \(\lambda_j\)
(\(j\in I\)) spectral parameters with \(\lambda_j(v(c_\alpha))\ne 0\) for all \(j\) and
\(\alpha\). Let \(Z\in\mathfrak a_0\), \(d\in\mathbb N\), \((\Omega,dy)\) an s-finite measure
space, and \(f:\Omega\to(X\to\mathbb C)\) with every \(f(y)\) in `polyExpSpace` for the
exponents \(\lambda_j\circ v\) and degree \(d\). Put
\[
  \Gamma_Y(x)=\Gamma_J'^K(v(x)+Z,Y),\qquad
  \tau_\omega(x)=e^{\omega(v(x))}\,\tau_J^K(v(x)+Z),
\]
with \(\Gamma'\) the function `gammaPrime`. Assume that \((y,x)\mapsto f(y)(x)\Gamma_Y(x)\) is
integrable for \(dy\otimes dx\) for every \(Y\). Then there are \(C\) and \(U\) such that

1. \(C\) is meromorphic in coordinates on \(U\) and \(0\in U\);
2. for every \(\omega\) with \(\operatorname{Re}(\lambda_j+\omega)(v(c_\alpha))>0\) for all
   \(j\) and \(\alpha\), the function \((y,x)\mapsto f(y)(x)\tau_\omega(x)\) is integrable
   and \(\int_\Omega\int_X f(y)(x)\tau_\omega(x)\,dx\,dy=C(\omega)\);
3. for some \(n\), the function
   \(Y\mapsto\int_\Omega\int_X f(y)(x)\Gamma_Y(x)\,dx\,dy-C(0)\) lies in
   `IsPolyExpWithin` \(A\) \(n\), where \(A\) is the set of
   \(\lambda_j\circ\mathrm{pr}_{J\cup S}\circ(\mathrm{id}-\mathrm{pr}_K)\) with \(j\in I\) and
   \(S\) a proper subset of the edges.

## Proof

By `exists_gammaPrime_eq_one_on_open_splitCell` there are \(Y_0\) and a nonempty open set
\(U_0\subseteq X\) on which \(\Gamma_{Y_0}=1\). Integrability for \(Y_0\) and Fubini make
\(y\mapsto f(y)(x)\) integrable for almost every \(x\in U_0\). A polynomial exponential that
vanishes on a nonempty open set vanishes identically (`eq_zero_of_eqOn_open`). So
`finiteFunctionSpaceIntegrableCoordinates` gives a linear isomorphism of the space with
\(\mathbb C^r\) whose coordinates of \(f(y)\) are integrable in \(y\). Hence
\(f(y)(x)=\sum_j E_j(y)B_j(x)\) with integrable \(E_j\) and fixed \(B_j\). The integral
\(\bar f=\int f(y)\,dy\) lies in the space (`integral_mem`) and is
\(\sum_j e^{\lambda_j(v(x))}p_j(x)\) with polynomials \(p_j\) of degree at most \(d\).

For each \(j\), `relativeGammaAllRootContinuation` applied to \(\lambda_j\) and \(p_j\) gives
\(C_j\) and \(U_j\). The proof takes \(C=\sum_jC_j\) and \(U=\bigcap_jU_j\). Integrability of
the twisted product follows from the coordinate expansion. Fubini turns both double
integrals into integrals of \(\bar f\) against \(\tau_\omega\) or \(\Gamma_Y\), which split
into the single-summand integrals (`gammaTerm_integrable`). The bound is
\(|I|\,(2^{|K\setminus J|}-1)(d+1)\).

## Provenance

The \(\Gamma'\) cutoff and its inversion formulas (17) and (18) are defined in
[H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, J. Amer. Math.
Soc. 12 (1999), §3, pp. 187–188](https://www.math.columbia.edu/~hj/S0894-0347-99-00279-9.pdf#page=15).
The expansion of the truncated period by this cutoff is their equation (26) and the
integration that follows it, [ibid., §7, pp. 194–195](https://www.math.columbia.edu/~hj/S0894-0347-99-00279-9.pdf#page=22).
Integrating the split profiles before the cone integral is the arrangement used in the
Library.
