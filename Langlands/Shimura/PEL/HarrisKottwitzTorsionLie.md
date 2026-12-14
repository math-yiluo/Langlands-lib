# Lie sections and characteristic torsion

For a group scheme $G$ over a field $k$, `lieSectionsKernel` identifies
global Lie sections with the kernel of reduction from $G(k[\epsilon]/\epsilon^2)$
to $G(k)$. This is an equivalence of types. It uses
`tangentSpaceAtPointDerivationEquiv` at the identity, the equivalence
between stalk derivations and rational tangent points, and
`Lie.kernelTangentEquiv`.

`lieSectionsKernel_map` proves naturality for group scheme morphisms. On
the stalk at a section, a homomorphism to the dual numbers is determined
by its augmentation and its derivation. Precomposition with the stalk map
preserves the augmentation. On germs, the formula for the derivation is
`tangentSpaceAtPointDerivationEquiv_dualMap`. Taking spectra therefore
identifies the differential with postcomposition of tangent points.

For a commutative group scheme in characteristic $p$,
`torsion_lieMap_bijective` applies naturality to $G[p]\to G$. Its map on
the identity kernels is the equivalence `torsionLieKernelEquiv`, since
multiplication by $p$ kills every such infinitesimal point. The differential
on global Lie sections is consequently bijective.
