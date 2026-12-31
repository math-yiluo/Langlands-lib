# Relative factors through intermediate regular rows

The comparison of transfer and Levi restriction in Arthur, *A stable
trace formula I*, §10, pp. 139–140, uses factors normalized as in §4,
(4.1)–(4.4). When comparing two descents one may also have to change
auxiliary data. The following algebra separates the local test scalars
from the corrections determined by the reference points.

`OrbitMap.trans` composes lifts of matching indices. The intermediate
lift given by coverage is conjugate to the desired point. Preservation
of conjugacy by the second map proves coverage of the composite.
`Reference.invariant` cancels the nonzero base factor from invariance
of the absolute factor.

For two references $l,r$, `Adjustment` records units $u_v$ with
product over $V$ equal to $(p_l c_l)/(p_r c_r)$, where $p$ denotes the
pairing and $c$ the canonical product outside $V$. The units can all
be one if the pairings and outside products agree. Another choice is
$b_{r,v}/b_{l,v}$ by the two base product identities. Corrections
compose by multiplication and reverse by inversion.

`Along` requires $t\rho_l(p)=u_v\rho_r(Ip)$ for each matching point,
with $t$ the multiplier of the test and $I$ the lift. With the base
ratio, `along_of_absolute` proves this from the absolute comparison
$t\Delta_l(p)=\Delta_r(Ip)$. Substitution proves `Along.trans`, and
invariance allows replacing lifts by conjugate ones. For a lift in the
opposite direction whose composite is conjugate to the identity, a
nonzero multiplier gives the reverse comparison with inverse multiplier.

`Along.pair` compares two such maps to a common ambient row on points
with conjugate ambient lifts. Their relative weights differ by the
quotient of the two corrections. This only uses invariance and the
nonvanishing of the correction units. It requires no choice of a
matching point in an empty row. The local relative comparisons or the
absolute identities supplying them remain hypotheses here.
