# Normalizing by the differential of the upper root map

`normalizeUpperCoordinates` returns the modified pinning together with
its upper coordinates. It uses choice for the root trivialization and
retains the two original homomorphisms as the fields `x` and `y`.

`TransferFactor.exists_rootPinning_normalizing` constructs the
normalization used in the root representatives of Langlands–Shelstad,
*On the definition of transfer factors*, §2.1. Let \(x\) be an additive
homomorphism equivariant under a torus through a chosen simple root.
Assume characteristic zero, an affine target, an existing trivialization
of each simple root space and \(x(1)\ne 1\). The trivialization at the
chosen root can be replaced so that \(x\) has the specified differential,
without changing the other simple root vectors.

Indeed, if the derivative vanished on the unit tangent,
`additiveGroup_hom_ext` would identify \(x\) with the zero homomorphism.
By `VectorGroup.IsTorusEquivariant.lie_range_le_weightSpace` this nonzero
derivative belongs to the relevant weight space. Pull it back along the
old trivialization, obtaining a nonzero scalar. Precomposing the
trivialization by multiplication by that scalar makes the image of
\(1\) exactly the derivative.

`EllipticSL2.exists_upperRootCoordinates` applies this construction to
the geometric group in Galois pinning data. The prescribed upper matrix
at \(1\) has a nonzero upper-right entry, so the nonidentity hypothesis
follows. The new pinning keeps the torus, inclusion, root datum and
base. The two equivariant maps, the diagonal formula and both matrix
values are inputs. The resulting coordinates refer to the adjusted
pinning.
