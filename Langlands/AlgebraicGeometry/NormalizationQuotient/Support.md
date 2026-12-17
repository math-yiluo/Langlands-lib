# The scheme-theoretic support of the normalization quotient

This module derives geometric properties used in the proof of Ngô's
Proposition 5.1.2 (1). The proof of `geometricallyReduced` follows the
smooth-open argument in `SimultaneousNormalizationFibers`. On the open where
$\xi$ is an isomorphism the curve family is smooth because $\xi$ followed by
$y$ is smooth. Every fibre is reduced and has this dense smooth open, giving
geometric reducedness. Properness and birationality of $\xi$ imply
surjectivity by closedness of its dense image.

For finite $\xi$, the cokernel $Q$ of the structure map is quasi-coherent
and of finite type by the corresponding direct image and cokernel results.
`supportIdeal` is its annihilator ideal sheaf. `outside_support` shows that
its closed subscheme misses every open on which $\xi$ is an isomorphism.
Indeed the structure map restricts to an isomorphism, as seen on sections
of all smaller opens. The cokernel has zero stalks there, and
`Scheme.Modules.supp_eq_support_schemeTheoreticSupport` identifies its support
with the underlying closed set of the subscheme.

In each Noetherian fibre of dimension one the complement of the given dense
open is finite by `SimultaneousNormalization.finite_compl`. Its image under
the fibre inclusion contains the part of the support over the chosen base
point. The closed immersion is injective, so its composite with $y$ has
finite fibres. This composite is proper, hence finite by local quasi-finiteness.
`directImage_qc` transports quasi-coherence along the composition isomorphism
for a direct image from such a support.
