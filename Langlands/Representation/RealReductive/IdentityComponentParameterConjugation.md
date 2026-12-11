# Cartan parameters under ambient conjugation

Let \(G^0\) be the identity component of a real reductive group \(G\). Conjugation
by \(a \in G\) defines a continuous automorphism of \(G^0\). Its adjoint map
intertwines the adjoint actions of \(g \in G^0\) and \(aga^{-1}\), and tensoring
with \(\mathbb C\) gives the corresponding identity on the complex Lie algebra.

The compact Cartan subgroup is defined by a pointwise centralizer in \(G^0\).
The adjoint identity restricts the group automorphism to an equivalence of the
compact Cartan subgroups of a Cartan and its image. The exponential identity
`exp_identityComponentAdjoint` then transports a character differential along
this equivalence. Continuity of the equivalence transports analytic integrality.

Transport of linear forms by inverse adjoint action takes positive systems to
positive systems by transporting their defining test vectors. It commutes with
the half sum of roots. For conjugation by an element of the maximal compact
subgroup, the root pairings in `IdentityComponentCartanConjugation` give
preservation of dominance, regularity, and the positive roots selected by a
form. Together with analytic integrality this transports Harish-Chandra
parameters. Simplicity of positive roots and compactness of roots are preserved,
so the nondegeneracy condition on limit parameters also transports.
