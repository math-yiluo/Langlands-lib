# Building the adelic action of a restricted tuple

The auxiliary lemma `pullback` takes the union of the initial places and
the exceptional places of the tuple. Outside this finite set the fixed line
condition puts the unit vector in the fixed space. Each pullback acts
isometrically, and its orbit maps are continuous by composition with the
coordinate map. To prove local uniformity, take a compact neighbourhood of
an adelic point. The covering hypothesis gives one finite set outside which
every coordinate of the neighbourhood lies in the integral subgroup.
Enlarging the first set by this one gives the required stabilizers.

`sliceAction` applies `RestrictedHilbertStatement` to these factors. On each
parameter space choose the local image spaces and trace table supplied by
`OnSlice`. Use `SliceFactorsStatement` to present each generator as a
separated test. Its local integrals have the chosen common images at the
displayed places. Elsewhere the integral is a line projection or zero,
according to membership in the distinguished local subset.

These are the operator hypotheses of `PacketActionStatement`. Apply it with
`PureFactorsStatement` and `UniformRangeStatement`, using the seminorm
identity for a bound with constant one, density of the generators and the
span of the family. It gives one action on the full symmetric module and a
continuous operator family with common finite-dimensional image on every
parameter space. The resulting test action and this same realization
witness `AdmissibleFactors.Realizes`.
