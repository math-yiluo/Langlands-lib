# Localization of a realized virtual object

`VirtualReference.IdentifiedRealization` records a realization of the prescribed
triple and a rational isomorphism from the reference object which intertwines
the action and virtual Frobenius. The isomorphism need not preserve the
polarizations. The definition packages the inputs to `exists_marking` together
with the local comparisons in `VirtualDatum.Realizes`.

Suppose the algebra is division, the rational component is regular and
elliptic, the norm matches, and the prescribed differences describe the
reference. The two multipliers agree with that of the rational component.
Thus `exists_marking` produces the rational coefficient of the pulled back
polarization. `IdentifiedRealization.locallyMarked` applies `Marking.equivalent_away`,
`Marking.equivalent_atP` and `Marking.equivalent_real` to this same coefficient,
then uses the inverse identification in `Marking.changedBy`.

Given any rational change realizing the prescribed local differences,
`IdentifiedRealization.unique_class` applies `locallyMarked_iff_unique`.
The realized object is isogenous to the chosen `hasseObject` for exactly one
pair in the product of the ambient Hasse kernel and the relative Hasse kernel
of the centralizer inclusion.
