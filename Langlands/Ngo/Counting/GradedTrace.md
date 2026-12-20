# Graded automorphisms and alternating traces

In the transverse comparison of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §§8.8.3–5, the trace identity over extensions supplies a family of
power traces. This module derives a linear algebra criterion for using such
identities with degreewise weight information.

Given a family $F_i$ of linear automorphisms of integer-graded spaces over
$K$, `gradedCharpoly` takes each characteristic polynomial over $K$.
`gradedPowerTrace` is the finite-support sum of $(-1)^i\operatorname{tr}(F_i^n)$
with Lean's `finsum` convention. The comparison assumes finite dimension in
every degree and that each family of spaces vanishes outside some finite
set. There is no common bound prescribed in advance.

`gradedPowerTrace_map` reduces the sum to any finite set containing the
nonzero degrees, then expresses each mapped trace as a power sum of complex
roots using `complexPowerTrace_eq_rootPowerSum`. Invertibility also gives
the nonvanishing constant term of every mapped polynomial.

`gradedCharpoly_eq_of_weights` takes one embedding $K\to\mathbb C$, an
integer $q>1$ and a common shift $w$. It assumes that all roots in degree
$i$ have complex weight $i+w$ in that embedding and that the two alternating
power traces agree for every sufficiently large exponent. For each requested
degree, form a finite set containing it and both supports. Apply
`SeparatedRoots.eq_of_eventual` on that set and use injectivity of the
embedding to get equality of characteristic polynomials over $K$.

Conversely, `trace_pow_eq_of_gradedCharpoly_eq` gives equality of traces in
each degree at every nonnegative exponent, directly by the complex trace
formula. This direction requires neither bounds on degrees nor purity.
