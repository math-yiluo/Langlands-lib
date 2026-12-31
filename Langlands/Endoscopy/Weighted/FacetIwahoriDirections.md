# Relative directions and the roots of the minimal Levi

The rational directions of `FacetIwahoriHecke` are invariant rational forms
on the character lattice. `Chart.Realizes.exists_multiple_restrict` clears
the denominators of such a form. The integral form descends to a cocharacter
in the chart apartment by `FacetApartmentDescent`. The factorization in
`FacetSplitFlat` then realizes it as a cocharacter of the maximal split torus.

Conversely each split cocharacter gives an invariant form by
`Chart.InApartment.weight_transport`. The perfect pairing on the split torus
therefore implies that transport does not change the restriction of a
character. It also proves that equality on all rational directions is
equivalent to equality of restrictions. Applying this criterion to a root
and the zero character identifies `Transport.minimalRoots` with the roots in
the chart that vanish on the maximal split torus.
