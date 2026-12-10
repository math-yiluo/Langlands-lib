# Spherical transfer in cyclic coefficient coordinates

The reference component and the base field form the unramified p-adic tower
of a coefficient cycle. `Cycle.fieldBaseChange` is the spherical
general linear base-change homomorphism for this field extension.

For a tensor in cycle coordinates, `Cycle.areConcordant_sphericalTensor`
applies the field fundamental lemma to the ordered Hecke product of the
component functions. The cyclic product reduction identifies this
product with the convolution along the cycle. The matrix coordinate maps
and normalized Haar comparisons carry the resulting concordance to the
supplied coefficient algebra and base field. This works in all positive
ranks, including the multiplier in rank one.
