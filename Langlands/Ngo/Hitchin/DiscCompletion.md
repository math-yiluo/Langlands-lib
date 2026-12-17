# The completion induced by a projected disc

`FormalDisc.completion_of_projected_disc` is a local calculation for the
formal discs of `Langlands.Ngo.Hitchin.Jet`. Suppose that a disc over a
field Ω on a smooth curve over Ω projects to the coefficient extension of
a disc over K. If the length-two truncation of the latter is a closed
immersion, the map on the stalk of the smooth curve identifies its
completion with Ω⟦X⟧. The projection to the original target need not itself
be smooth.

The length-two closed immersion factors through the spectrum of a stalk,
where it is still a closed immersion. Lifting the class of X gives a germ
mapping to X modulo X². Coefficient extension preserves this property,
and pulling the germ back along the projection gives the same congruence
on the smooth curve.

The centre of the Ω-disc comes from a section over Ω, hence is closed,
and the smooth curve has a discrete valuation ring there. The image of
the lifted germ is X times a unit, so the maximal ideal extends to (X)
and the local map is injective. Torsion freeness gives flatness. The
structure map supplies all constant series and thus the residue field
isomorphism. Applying `exists_adicCompletion_ringEquiv_of_flat` and the
completeness of Ω⟦X⟧ now gives the required ring isomorphism together with
its compatibility with the original map.
