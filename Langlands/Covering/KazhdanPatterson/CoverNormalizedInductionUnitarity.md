# Unitarity of normalized induction on a local cover

Let \(F\) be a nonarchimedean local field and \(n\) a natural number
that is nonzero in \(F\). Use a central \(\mu_n(F)\)-cocycle extension
of \(\mathrm{GL}_r(F)\), equipped with the topology from a supplied
open local splitting.

A continuous proper surjective homomorphism sends left Haar measure to
left Haar measure. Its pushforward commutes with right translation and
scaling, so the two modular characters agree along the homomorphism.
The ambient cover has trivial modular character by this comparison with
\(\mathrm{GL}_r(F)\). The covered Levi has trivial modular character by
the same comparison with the product of general linear groups. For the
Levi comparison, a compact subset of the block product embeds in the
linear group and has compact inverse image in the cover. The closed Levi
subspace identifies this inverse image with the preimage in the covered
Levi.

The canonical splitting identifies the lifted radical with the linear
radical, a closed subgroup of the upper unipotent group and a limit of
compact subgroups. Consequently the lifted radical is unimodular. The
modular character of the actual covered semidirect product is the Haar
modulus of the Levi action on that radical. The equality is recorded in
`kpParabolic_modularCharacter_eq`. The open splitting charts and the finite kernel give the second countability needed for this semidirect product computation.

Fix a standard block shape and a faithful coefficient character of
\(\mu_n(F)\). Given an invariant positive definite Hermitian form on
a smooth genuine representation of the full covered Levi,
`kpNormalizedInductionPositiveForm` gives such a form on its
`kpNormalizedInduction`. It integrates the inducing form using the compact
covered flag quotient. The covariance agrees with the closed semidirect
normalization, so the isomorphism of the two models transfers the resulting
form to the genuine normalized induction.
[Compact quotient proof](../../Representation/Aubert/General/NormalizedInductionUnitarity.md)
