# Comparing integral levels in algebraic families

Let \(T\) be an affine scheme over a number field \(F\). Suppose that regular
maps
\[
 T\times_F G\longrightarrow G',\qquad
 T\times_F G'\longrightarrow G
\]
specialize at \(t_v\in T(F_v)\) to the comparisons between two
[component localizations](ComponentLevels.md) with a common target. Assume
that every regular function on \(T\) takes integral values at \(t_v\) outside
a finite set, which may depend on the function. Then the two transported
levels agree at almost all places where the parameters are defined.
`ComponentLocalization.eventually_level_eq_of_family` gives this implication
for any domain of definition \(S\) among the finite places. The conclusion
at \(v\) requires \(v\in S\).

The comparison hypotheses are equalities on all coefficient points. For
example, the first map evaluated at \((t_v,x)\), followed by the second
localization's `fromPlaceEquiv`, must give the first localization's
`fromPlaceEquiv` at \(x\). The proof uses no extension of either morphism to
an integral model.

## Uniform integrality

`UniformlyIntegralPoints` allows a whole set of points at each place.
For each regular function, one finite exceptional set must work for all
these points. The lemma `UniformlyIntegralPoints.binary` proves stability
under evaluation of a morphism \(X\times_F Y\to Z\) of affine schemes.
Evaluate a regular function on the image of the universal pair over
\(F[X]\otimes_F F[Y]\). Naturality in the coefficient algebra identifies
the value at an arbitrary pair with evaluation of this tensor. Induction
on tensors reduces the assertion to closure of the local integers under
addition and multiplication.

The [fixed integral subgroups](../../Global/FiniteTypeIntegralFamily.md)
of \(G\) have this uniform integrality property.
`ComponentLocalization.eventually_specialize_mem` combines it with uniform
integrality on \(T\). On \(G'\) it suffices to test a finite set of
functions from an arithmetic model, by the
[integral model comparison](../../Global/IntegralModelComparison.md).
Taking the union of the exceptional sets for these tests proves one
inclusion. Applying the same argument in reverse and using the comparison
equalities proves `eventually_level_heq_of_family`. This form also allows
two provably equal local target components. The partial family version
takes the set of parameters at \(v\) to be the range of \(t_v\) as the
proof of \(v\in S\) varies and identifies the two conventions for
[completed integers](../../Global/FiniteCompletionIntegers.md).
