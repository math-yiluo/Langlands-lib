# Fine presentations of the outer inductions

`CuspidalInductionStages.leviSeries` is the normalized induction inside the
full Levi with the original discrete coefficient transported to the inner
zero Levi. The exponent is the imaginary inner exponent. The chosen model
`onLevi` may have a different Hilbert space. In `exists_leviSeries_embedding`
the inverse of the given coefficient isometry induces a unitary change of model.
Composing with the embedding of a summand gives an isometric intertwiner into
`leviSeries`.

`exists_fine_of_constituents` uses the constituent statement associated with
Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability for
real groups* (1983), §3.7, printed pp. 3.19–3.22, as a hypothesis. The
application to the full Levi is an internal consequence of this statement.
The identification of zero Levis transports cuspidality and the discrete-series
property. The zero group of a zero Levi is the whole zero Levi, giving unitarity
of the transported coefficient. Unitarity of each summand on the full Levi
follows from its temperedness and trivial action of the central split part.
Thus the constituent hypothesis gives a fine presentation with imaginary
exponent for the summand.

Finally `exists_fineBasicRefinement` induces that presentation to the ambient
group. The resulting parabolic lies inside the outer parabolic. Its split part
contains the outer split part, with the prescribed exponent there and purely
imaginary restriction to the directions in the outer zero Levi.
