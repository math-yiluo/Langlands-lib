# Slope dimensions and Swan conductors of finite direct sums

`finrank_slopeSummand_directSum` computes the dimension of each slope space
of `FiniteRepresentation.directSum` as the sum of its dimensions in the
component representations. At slope zero, an intertwiner preserves the
wild-inertia fixed vectors. At a positive slope it preserves the fixed
vectors and the kernel of the coinvariant quotient used in the definition
of `slopeSummand`. At a negative slope the subspace is zero.

The inclusions and projections of the direct sum are intertwiners.
The map obtained by including all the component slope spaces into the
direct sum is injective. Its image lies in the slope space by the
inclusions, and every vector of the slope space is in the image by the
projections. The dimension formula follows from this description of its
image.

`ladicSwan_directSum` applies the dimension formula to the weighted sum
in Laumon, *Transformation de Fourier, constantes d'équations
fonctionnelles et conjecture de Weil* (1987), (2.1.2.4)–(2.1.2.5),
printed p. 152. It assumes finite slope support of the direct sum.
Outside that support the sum of the component slope dimensions is zero,
so every component has dimension zero there. This lets the proof commute
the finitely supported sum over slopes with the finite sum over components.
