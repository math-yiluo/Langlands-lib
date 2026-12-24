# Whittaker coefficients on a product group

The endoscopic side of the comparison in AGIKMS, arXiv:2410.13504v3,
Appendix D.3, pp. 183–184, involves regular terms on the two factors.
`TensorCoefficientStatement` gives a way to compute the regular terms in
their product directly from the individual Whittaker tests.

Use two `GermModel`s over the same nonarchimedean local field of
characteristic zero with the same unitary additive character. Each group
is locally compact, Hausdorff, totally disconnected and second countable,
with a regular Haar measure invariant also on the right. Assume the
external tensor products of the families are admissible and irreducible.

The conclusion supplies a `TensorExpansion`. Its `model` has the
componentwise action, product chart and measure, orthogonal sum of the
forms, and the character germ `tensorGermData`. At a regular pair $(a,b)$,
suppose each factor satisfies `GermModel.AtOrbit` for its chosen subgroup
and character. This includes the support exclusions, Whittaker lattices
and proportionality of functionals to any nonzero one. Then the coefficient
for $(i,j)$ is one if $\pi_i\boxtimes\sigma_j$ has a nonzero functional
for the product character, and zero otherwise. There is no lattice
hypothesis on the product. The result does not supply the two individual
lattice tests or the orbital transfer identity.
