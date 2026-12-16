# Selected local tests for the trace comparison

`KPTraceCoverData.SelectedTest` collects the finite-place requirements for
the two adelic trace operators and for orbital matching. It takes the two
original functions $f,u$ and their central averages $g,z$ as separate
arguments. It requires compact support, continuity and local constancy for
$f,u$, inverse coefficient equivariance for $u$, and `kpTraceFiniteMatch`
for $g,z$. The first flag requires supercuspidality on both sides, with the
covering assertion in local twisted coordinates. The second requires
regular elliptic support of both original functions after projection to
the linear group and `kpTraceExceptionalZero` for $g$. The latter gives
orbital vanishing for rational regular semisimple elements whose $n$th
powers fail to be regular elliptic.

`exists_selectedTest` constructs these functions from a `KPComparisonPair`
with `HasEllipticSupport`. Fix the split topology and the four Haar measures
on the centres and scalar group as in the theorem. Two positive rescalings
work for every compatible choice of characters and comparison pair. The
linear function is scaled directly. On the covering side one first projects
to the inverse coefficient character and changes coordinates. The averages
are taken with the local characters specified by restriction.

The construction combines `exists_kpTrace_selected_factors` with
`kpTraceSelectedFactor_properties`. The single-place embedding of the centre
is continuous, so `continuous_restrictedCentre` gives continuity of the
restricted covering character. Local constancy follows by composition with
the homeomorphism and multiplication by the scalar. The identity for the
linear average allows `KPComparisonPair.exceptionalZero` to supply the last
vanishing assertion. This is an internal assembly of the local hypotheses
for the comparison in Flicker–Kazhdan, §20, equation (20.1).
