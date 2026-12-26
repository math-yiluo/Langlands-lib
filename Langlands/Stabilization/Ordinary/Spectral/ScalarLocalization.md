# Localization by bounded scalar multipliers

Arthur, *A stable trace formula I*, §10, pp. 144–146, Proposition
10.7, passes between coefficients and distributions. This module
derives a sufficient condition for the test approximation used in
`ProperLocalization`. The construction is a polynomial approximation
argument for the transform of a complex vector space of tests.

Let $V_x(f)$ be the linear transform at $x$ and $\mu$ the measure on
the label space. A real function $a$ satisfies `Acts` if for each
test $f$ there is a test $g$ with
$$
V_x(g)=a(x)V_x(f)
$$
almost everywhere. The null set may depend on $f$. Addition,
composition of the test substitutions and scalar multiplication
show that every real polynomial in $a$ also acts.

`Generators` assumes a generating family of sets, each agreeing
almost everywhere with the strict positivity set of an essentially
bounded acting real function. It also supplies a sequence of tests
that together detect almost every label.

For $|y|\le R$, approximate
$$
r_n(y)=\min(1,n\max(y,0))
$$
uniformly by a polynomial with error less than $1/(n+1)$, using
the real Weierstrass approximation theorem. These polynomials have
absolute value at most two on the interval. Their pointwise limit
is $1$ for $y>0$ and zero for $y\le0$, including the boundary.
`cut_positive` applies them to the multiplier of each generator.
`cut_inter` multiplies the approximants and their bounds. Induction
on the generated $\pi$-system therefore gives a uniformly bounded
sequence of acting multipliers converging almost everywhere to each
of its indicators.

For a detecting test $f_i$, choose a test realizing each multiplier
on $f_i$. Countability allows all these identities to hold on the
same set of full measure. The absolute values of the resulting
transforms are bounded by a constant times $|V_x(f_i)|$.
`Generators.localization` thus provides `TestLocalization` with a
single term in each dominating sum. `UnitaryExpansion.localization`
specializes this construction to ordinary traces and the proper
inducing measure. Existence of the scalar generators and detecting
tests for a given expansion remains an input.
