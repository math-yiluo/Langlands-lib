# Fourier invariance of a quadratic phase sum

For a circle-valued bicharacter $b$ and countable subgroup $\Gamma$ of a measurable abelian group $X$, `HasPhasePoisson` asks for the lattice summation equality for all translates of all modulations of a fixed test $f$, using the positive Fourier kernel $b$. The measure is translation and negation invariant. The following construction combines `QuadraticPhasePoisson` and `PhaseFourierInversion` to model the rank one sum with a point term, a zero frequency, and a family of nonzero quadratic frequencies.

`quadraticPhaseSeries` is the expression
$$ f(0)+\int f(x)\,d\mu(x)+\sum_i\int f(x)q_i(x)^{-1}\,d\mu(x). $$
Suppose the measurable phases are trivial on the lattice. For each index $i$ suppose an additive, measure-preserving measurable equivalence $T_i$ permutes the lattice and satisfies
$$ q_i(x+y)=q_i(x)q_i(y)b(x,T_i y),\qquad q_{e(i)}(T_i x)=q_i(x)^{-1} $$
for a permutation $e$ of indices. For the pairing $B(x,y)=b(x,T_i y)$, Poisson summation on the translated modulation by $y$ follows from the original hypothesis by choosing frequency $T_i y$ and reindexing lattice points. The $B$-transform is $\widehat f\circ T_i$. Thus `integral_phaseFourier_inversePhase` changes variables by $T_i$ and uses `integral_quadraticPhase_fourier` to identify term $e(i)$ for $\widehat f$ with term $i$ for $f$.

`quadraticPhaseSeries_fourier` also assumes integrability of the test and its transform, absolute summability of the test on the lattice, a unit mass fundamental domain, and the lattice character conditions of `integral_phaseFourier_eq_zero_eval`. Fourier inversion at zero exchanges the first two terms. Reindexing the remaining `tsum` gives invariance. This is an equality of Lean sums under permutation and does not establish convergence of the series over phases.
