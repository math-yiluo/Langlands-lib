# The all-root coefficient as a continued split integral

The module `Langlands.Global.AdelicRelativeGammaAllRootContinuation` shows that the
all-root term of a single polynomial-exponential summand of the relative \(\Gamma'\)
integral is the value at zero of a meromorphic continuation of the twisted chamber
integral.

Let \(G\) be connected reductive over a field \(k\) with a maximal split torus \(T\), a
generic cocharacter \(\nu\) and relative root reflection data \(D\). Let \(J\subseteq K\)
be sets of simple roots, \(X=\mathbb R^{K\setminus J}\) with Lebesgue measure,
\(v=\) `splitCoordinateVector J K`, \(c_\alpha\) the all-root cone direction of
\(\alpha\in K\setminus J\), and \(\mathrm{pr}_I\) the projection `levelProjection`. Spectral
parameters are real-linear maps \(\omega:\mathfrak a_0\to\mathbb C\).

## Statement

`RelativeGammaAllRootContinuationStatement`, proved as
`relativeGammaAllRootContinuation`. Let \(\lambda\) be a spectral parameter with
\(\lambda(v(c_\alpha))\ne0\) for every \(\alpha\), let \(Z\in\mathfrak a_0\), and let \(p\) be
a polynomial function on \(X\) of degree at most \(d\). Then there are \(C\) and \(U\) such
that

1. \(C\) is meromorphic in coordinates on \(U\) and \(0\in U\);
2. for every \(\omega\) with \(\operatorname{Re}(\lambda+\omega)(v(c_\alpha))>0\) for all
   \(\alpha\), the function \(x\mapsto e^{(\lambda+\omega)(v(x))}p(x)\tau_J^K(v(x)+Z)\) is
   integrable, with integral \(C(\omega)\);
3. the function
   \(Y\mapsto\int_Xe^{\lambda(v(x))}p(x)\,\Gamma_J'^K(v(x)+Z,Y)\,dx-C(0)\) lies in
   `IsPolyExpWithin` for the exponents
   \(\lambda\circ\mathrm{pr}_{J\cup S}\circ(\mathrm{id}-\mathrm{pr}_K)\), \(S\) a proper subset of
   the edges, with bound \((2^{|K\setminus J|}-1)(d+1)\).

## Proof

`relativeGammaAllRootTerm` gives a vertex \(s\) and a polynomial \(P\) in the cone
coordinates. For convergent exponents \(l\), the chamber integral is
\(e^{-l(v(s))}\) times `allRootConeValue` of \(l\circ v\) and \(P\). The \(\Gamma'\) integral
minus this value at \(l=\lambda\) has only proper exponents. At \(l=\lambda+\omega\), the
values of \(l\) on the cone directions and at \(v(s)\) are affine in \(\omega\). The
translated orthant formula `translatedOrthantMeromorphy` then shows that
\[
  C(\omega)=e^{-(\lambda+\omega)(v(s))}\,
    \text{negativeOrthantRegularizedIntegral}\bigl((\lambda+\omega)(v(c_\alpha))\bigr)_\alpha(P)
    \cdot\text{changeConst}
\]
is meromorphic in coordinates on the set where all
\((\lambda+\omega)(v(c_\alpha))\ne0\), which contains \(0\). By construction \(C\) agrees with
the cone value, which gives the second and third statements.

## Provenance

This is the single split-polynomial summand of the comparison between the regularized
truncated integral and its polynomial part. The continued translated cone formula
follows P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023),
109107, §7, p. 24, as formalized in `negativeOrthantRegularizedIntegral`. The all-root term uses the \(\Gamma'\)
expansion of [H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*,
J. Amer. Math. Soc. 12 (1999), §7, equation (26), p. 194](https://www.math.columbia.edu/~hj/S0894-0347-99-00279-9.pdf#page=22).
