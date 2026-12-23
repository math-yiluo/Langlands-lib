# Iwasawa heights under identification with a face Levi

This is an auxiliary comparison for the local factors in Halleck-Dubé,
Lemma 16.14, equation (16.2.2), p. 154, with the ordinary weighted integrals
of Definition 16.5 and Theorem 16.6, p. 152. The criterion here is derived
from the Iwasawa definition of the height.

Fix an identification `T` as in `LocalFaceIso`. Its `inclusion` sends a
rational point of the smaller group back through the identification and
then into the ambient group. It sends integral points to integral points.
`T.Base i` requires a homomorphism $i$ on rational points of the base Levis
commuting with these inclusions and preserving the lifts of the negative
valuation heights to the common real vector space. `T.Radicals` asks for
equality of two sets of subgroups of the smaller rational group. One is
obtained by pulling back the radicals of all ambient charts refining the
face. The other consists of the radicals of the smaller charts.

`Base.chart_height` uses just one containment between two such subgroups.
Factor a smaller point as $mnk$ in its chart. The image of $n$ lies in the
ambient chart radical by that containment. The compact factors disappear
by right invariance of each height and the radical factors contribute zero.
The remaining equality is precisely the valuation condition on $m$.
`Base.heights` chooses matching charts in each direction using `Radicals`
and gets `T.Heights`, equality of the sets of lifted negative heights before
projection. Chart multiplicities do not enter this argument.
