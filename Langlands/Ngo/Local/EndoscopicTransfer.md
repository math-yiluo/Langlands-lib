# Endoscopic transfer over the disc

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.11, p. 54,
pulls the morphism of §2.5.1 back to the endoscopic arc. In split
coordinates let \(H\) be a root subdatum of \(G\) and let the two
commutative affine groups on the invariant bases have specified
identifications of their point functors with the cameral root functors.

For an arc \(a_H\) on the endoscopic base, `endoscopicTransfer` is the
homomorphism from the group on the composed arc to the group on \(a_H\).
It identifies direct and iterated pullbacks and then pulls back
`Cameral.transferScheme`. Thus the morphism uses the restriction of
equivariant maps specified by the two identifications.

`isIso_endoscopicTransfer` assumes `CameralTransferRegularStatement`
and good characteristic for both based root data. If the ambient
discriminant has nonzero image in \(K[[t]]\), its image in \(K((t))\)
is a unit. The regular-locus criterion gives bijectivity on tests over
this generic point and hence an isomorphism of the pulled-back schemes.
Naturality of the comparison of pullbacks identifies this with the
generic isomorphism for the disc homomorphism.
