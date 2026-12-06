# Restricted cyclic stable descent at the CM conjugate pair

`restrictedCyclicStableDescent` proves `RestrictedCyclicStableDescentStatement`
at its four independent universe parameters. For a prime-degree Galois
extension of CM fields, a stable cuspidal realization with unitary central
character and supercuspidal components above the given conjugate pair is a
weak base change of a cuspidal class over the base field. Each of the two
distinct finite places has a unique place above it, and ramification is
allowed. [Exact statement](RestrictedCyclicStableDescentStatement.md)

The Lean proof applies `restrictedCyclicStableDescentReduction` to
`Langlands.BaseChange.twistedSupercuspidalCuspFormMatching`. The matching
theorem supplies concordant local cusp forms with nonzero twisted trace for a
generator-stable supercuspidal representation. It is instantiated at
`.{uF, uF, uF}`, as required by the two-place comparison over an extension
presented in the base field's universe. [Local matching proof](../../BaseChange/TwistedSupercuspidalCuspFormMatching.md)

The reduction uses the simple trace comparison at the two given places. It
chooses one spectral presentation realizing both supercuspidal components,
applies the comparison after transporting the extension to universe `uF`, and
reindexes the resulting weak base change along the algebra isomorphism to
recover the original extension in universe `uE`. It then takes the
isomorphism class of the descended cuspidal realization. The presentation
universes `uV` and `uW` remain independent. [Two-place reduction](RestrictedCyclicStableDescentReduction.md)

This is the restricted existence clause of Arthur–Clozel, *Simple Algebras,
Base Change, and the Advanced Theory of the Trace Formula* (1989), III.4.2(d),
printed p. 202, with proof on pp. 203–210. The two-place comparison adapts the
simple trace formula argument of I.6.3, printed pp. 54–57.
