# Naturality of the translated ball de Rham comparison

The small-level transporter with ordinary finite adelic element \(a\) lifts
to \((z,t,g)\mapsto(z,t,ga)\) on the translated ball cover of the Harris CM
double quotient. It carries a cover label \(((\gamma,k),p)\) to
\(((\gamma,a^{-1}ka),p)\). The relation on real frames, the action on the
ball, and the coefficient action agree under this correspondence. The
double-quotient description is that of Harris and Taylor, *The Geometry and
Cohomology of Some Simple Shimura Varieties* (2001), §III.1, p. 92.

The lift induces pullbacks of equivariant differential forms and locally
constant sections. The two pullbacks commute with the augmentation of the
de Rham complex by `resolution_comp_formComplexPullback`. For rational
sections, the isomorphism from the Betti presheaf to the cover presheaf is
precomposition with the cover map into the double-quotient presentation.
The transporter square for this map gives the presheaf pullback square.
The sheafification unit then identifies the two pullbacks on the Betti
sheaves.

`cmHarrisFullComplexBettiDeRhamEquiv_naturality` combines these squares with
the naturality of the scalar extension map for the acyclic resolution. Its
proof computes the scalar extension square on pure tensors and extends by
tensor induction. It identifies the complexified Betti pullback for
division data with the homology map of the pullback on global forms.
