# Infinitesimal translation in the minimal compact picture

For a minimal parabolic pair in a finite central cover, compact restriction
identifies the smooth induced sections at each parameter with their common
compact picture. The linear equivalence
`minimalCoverInducedCompactRestrictionEquiv` uses the parameter twist to
realize this identification.

The operator `minimalCoverInducedCompactLieOperator` differentiates inverse
left translation along a lifted one-parameter subgroup. To see that it
preserves compact-finite vectors, let \(L\) be the span of the compact
orbit of the input. Conjugation by a compact element transports the
infinitesimal direction by the adjoint action. Expanding that direction in a
finite real Lie algebra basis puts the compact orbit of the derivative in
the sum of the images of \(L\) under the corresponding basis operators.
This sum is finite-dimensional.

This construction gives the compact-finite infinitesimal action in the
minimal principal-series picture used in the proof of Bernstein and Krötz,
[Smooth Fréchet globalizations of Harish-Chandra modules](https://arxiv.org/abs/0812.1684v3),
§11.3.
