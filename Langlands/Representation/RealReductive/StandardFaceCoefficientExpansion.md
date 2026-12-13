# Exact standard-face regrouping

`StandardFace.exists_standardFaceCoefficientExpansion` proves the standard-face
conclusion of `CoefficientAsymptoticsStatement` for a given chamber expansion
with finite leading exponents, under the group and function hypotheses of that
statement. It combines the expansion on the zero Levi with two facts about
supports.

## Uniqueness for subseries

`CoefficientExpansion.subexpansion` sets the polynomials outside a chosen
set to zero. The same finite collection of translates of the negative
positive-root monoid covers the resulting support. Thus this expansion
also has finite leading exponents. Absolute convergence on the open
chamber follows by comparison, and the sum agrees with the subtype sum.

If the subseries vanishes on the open chamber for all compact factors, it
is a chamber expansion of zero. On a nontrivial split space, take a nonzero
closed chamber vector $H$. One can take the regular element if it is nonzero.
Otherwise there are no positive roots and any nonzero vector works.
For any proposed leading exponent $\mu$, choose a real linear functional
with value $\operatorname{Re}\mu(H)-1$ on $H$. The zero function satisfies
the affine ray decay hypothesis for this functional. The resulting bound
on $\operatorname{Re}\mu(H)$ is impossible. On a trivial split space the
single term is itself zero. This proves that the original support misses
the entire chosen set.

## Application to a restriction fiber

An exponent missing from the zero Levi expansion would give a vanishing
fiber sum at every open chamber point. Indeed, project the point onto the
face and exponentiate the complementary offset in the zero Levi. The
fiber identity at these arguments gives the required vanishing. Subseries
uniqueness proves the reverse support inclusion.

Finally each positive root restricts to zero or to a positive root.
Induction on the additive monoid of positive root sums therefore carries
the chamber support bound to a finite family of translates on the face.
This proves finiteness and domination by the face leading exponents.

These deductions give the restriction and regrouping assertions in the
face expansion of Casselman and Miličić (1982), §6, using affine ray
comparison for the uniqueness step.
