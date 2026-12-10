# Roots and parameters on the identity component

`identityComponentCartanFormEquiv` transports forms by precomposition with the
inverse of `identityComponentCartanEquiv`. The base change of
`lieEquivToIdentityComponent` intertwines the Cartan brackets on root spaces. It
carries the complex span of the real skew-adjoint vectors onto the corresponding
span in the identity component because the two involutions agree on the ambient
algebra. Thus it preserves the roots and identifies the compact roots.

The ambient trace form has the same values on the identified Cartans. Uniqueness
of each trace-dual vector identifies the coroot vectors, so every root pairing
is preserved. The transported regular element defines the image positive
system. Linearity transports the half sum of a finite system, and an additive
decomposition of a simple root pulls back along the inverse equivalence. These
facts give the transport of dominance, regularity and nondegeneracy.

This is a change of variables in the root, positive-system and coroot
definitions of `HarishChandraParameter` and the compact-simple-root condition of
`LimitOfDiscreteSeries`. The underlying root and limit conditions follow Knapp,
*Representation Theory of Semisimple Groups* (1986), Chapter IX, p. 310, and
Theorem 12.26(b), p. 460.
