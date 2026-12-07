# Weak integrals under a compact symmetry

`SmoothWeakIntegral.HasIntegral.linear_eq_integral` evaluates a weak integral
in a smooth complex coefficient representation using an arbitrary complex-linear
functional. The integrand `x` is locally constant, and the measure `μ` is finite
on compact sets of a Hausdorff integration space with measurable open sets.
A compact open subgroup `K` fixes the weak integral `v`, acts on the integration
space by measure-preserving maps, translates `x` according to the coefficient
representation, and preserves each member of an increasing compact open
exhaustion. If `Λ ∘ x` is integrable, the conclusion is
\(\int \Lambda(x(a))\,d\mu(a)=\Lambda(v)\).

On each compact open set the truncation of `x` is a simple function with
finite-measure support. Its algebraic integral is `K`-fixed by covariance and
measure-preserving change of variables. Smoothness of the coefficient
representation gives the averaging map `Compact.averageMap`. Composing `Λ`
with that map gives a smooth functional that agrees with `Λ` on each of
these algebraic integrals and on `v`. The two scalar integrands therefore
give the same integral on each set in the exhaustion. The limit of these
set integrals gives the claimed equality.

`exists_compactOpen_exhaustion` constructs the exhaustion in a
sigma-compact, locally compact, totally disconnected Hausdorff space.
`exists_stable_compactOpen_exhaustion` saturates the sets under a continuous
compact group action. The saturated sets are compact by joint continuity and
open because each group element acts by a homeomorphism.

This argument supplies an algebraic coefficient calculation for the
finite-place integral in F. Shahidi, *Fourier transforms of intertwining
operators and Plancherel measures for GL(n)*, Amer. J. Math. 106 (1984),
67–111, (0.1), p. 72. Its use in a one-place factorization concerns the
intertwining integrals of C. Mœglin and J.-L. Waldspurger, *Le spectre
résiduel de GL(n)*, Ann. Sci. École Norm. Sup. (4) 22 (1989), 605–674,
§II.1 and Lemma III.1. The compact-exhaustion argument follows from
`SmoothWeakIntegral`, `AlgebraicIntegral`, and `Compact.averageMap`.
