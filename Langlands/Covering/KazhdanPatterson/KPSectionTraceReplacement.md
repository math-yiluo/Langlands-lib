# Spherical trace replacement

`IsAssembledSectionFamily` records a choice of both adelic tensors for every
local section index and every archimedean power index $2k+1$. The finite
factors outside the distinguished place come from fixed auxiliaries. The
complex tests use the detection radii of the fixed rational element.

`sectionTraceReplacement` assumes one factor $d$ compares the two operator
traces for every regular cell combination, every $k$ and every corresponding
assembly. It gives an assembly for the spherical pair at power index one and
both operator traces, with the same factor $d$. The Haar measure on the
complex general linear group and the Haar measure on the split parameter
are fixed throughout. The comparison can in particular be used with
$d = n\,\mathrm{kpSectionSplitScale}(n,\alpha)$.

The proof chooses an assembly at every index by `exists_assembled`.
`IsAssembledSectionFamily.placed` verifies the hypotheses for the two local
character moment formulas. The distinguished factors have common levels
and are locally constant by `KPSectionPlaceFamily`. Away from that place,
the identities with the fixed finite factors yield stationarity, local
constancy and the required auxiliary supercuspidal tests.

`IsPlacedSectionFamily.compare` uses the norm-one Haar measure in adelic
coordinates. The projection from the quotient by the lifted split centre
is proper and surjective. Thus an arbitrary Haar measure upstairs has
Haar pushforward. Scaling it by the ratio of the two Haar measures gives
exact equality with the chosen measure downstairs. The open projection
with compact kernel also gives right invariance. With these measures every
pair of trace witnesses has the compatibility required by
`KPSectionOperatorTraces`. The two moment formulas and
`HasLocalCharacterMoments.compare` now yield the traces at moment zero,
which has power index one.
