# Proper Levi traces from fixed adelic sections

`IsUniformOutside` requires tameness and uniform levels at each finite place
outside an exceptional set. It holds for every sufficiently large finite set
by `eventually_kpNumberFieldTamePlaces` and `eventually_uniformLevels`.
`uniformLetters` uses the uniformizer `kpFiniteUniformizer` at each such place.

`letter_realize` applies `letter_of_action` using `LeviSectionFamily.localAction`.
On every translated slice, the latter supplies right level invariance and
the standard and adjoint scalar identities for any uniformizer.

`sectionVectors` collects images of sections in any equivariant realization
for the given Hilbert action. The coefficient space can come from any genuine
discrete summand of a proper standard Levi, and the section must satisfy
`LeviSectionFamily.IsFixedSection` on all centralizer translates
simultaneously at all the specified places. Under the first
Mezo assumption, rank and completion hypotheses, `sectionVectors_parameter`
combines `uniformLetters_realize` (from `letter_realize`) with `IsDiscreteProper.leviParameter`.
The former gives the exact action on all the letters. The latter identifies
the same parameter family as a product of genuine lower rank systems almost
everywhere.

`AdelicUnitaryAction.leviTraceTerm` applies `KPLeviTraceTerm.of_heckeGenerators`
using `letter_adjoint`. It requires a trace-class test and a bounded map
whose composite with the test has range in the closed linear span of
`sectionVectors`. By `KPLeviTraceTerm.expansion` the resulting trace has a
convergent block expansion. Trace class and the range inclusion are hypotheses
on the operators, and no choice of an orthogonal decomposition of their
range is required.
