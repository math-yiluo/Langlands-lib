# The sign orbit in the real elliptic Weyl sum

`Langlands.Endoscopy.Real.realEllipticWeylSum` proves
[`RealEllipticWeylSumStatement`](RealEllipticWeylSumStatement.md).
For a sign tuple \(t\), let \(P(t)\) be the set of ordinary indices whose
planes have sign \(+1\). The orbit consists of the tuples \(z\) that agree
with \(t\) at the distinguished plane and satisfy \(|P(z)|=|P(t)|\).
Consequently there are \(\binom{m}{|P(t)|}\) possible assignments.

## Separating the distinguished plane

`EllipticSum.positivePlanes_eq` writes the number of positive planes as a
sum of indicators over `Option (Fin m)`. Splitting the sum by
`Fintype.sum_option` gives
\[
  \operatorname{positivePlanes}(t)
  = \mathbf 1_{t(\mathrm{none})=1} + |P(t)|.
\]
Here \(|P(t)|\) is `EllipticSum.positive t`. When the signs at `none`
agree, cancellation makes equality of the two total counts equivalent to
equality of the ordinary counts.

## Matching the signs

For a signed order \(w\), `w.index` fixes `none` and permutes the ordinary
indices. Since `w.pullSigns t` is the composite of \(t\) with this permutation,
restricting `w.index` gives a bijection from all positive planes of the
pullback to all positive planes of \(t\).

Conversely, given the two conditions on \(z\), `EllipticSum.exists_pullSigns_iff`
chooses a bijection \(P(z)\to P(t)\) using `Fintype.equivOfCardEq`.
`Equiv.extendSubtype` extends it to a permutation \(\sigma\) of `Fin m`
by matching the complements as well. Thus \(t(\mathrm{some}\,(\sigma i))\)
and \(z(\mathrm{some}\,i)\) are both \(+1\) on \(P(z)\) and both \(-1\)
off it, since an integer unit different from \(+1\) equals \(-1\).
This direction of the bijection gives the required pullback. The inversion
bits do not enter `pullSigns`, so the proof sets them all to `false`.

## Counting assignments

`EllipticSum.card_assignments` sends an element \(z\) of `Assignments t`
to the finite set \(P(z)\). Its inverse places \(+1\) at the indices of a
chosen subset of size \(|P(t)|\), places \(-1\) at the other ordinary indices,
and copies \(t(\mathrm{none})\). The count formula above verifies the total
number of positive planes. Membership recovers the chosen subset, and
`Int.units_eq_one_or` shows that the reconstruction recovers every original
sign. Applying `Fintype.card_congr` to this equivalence and then
`Fintype.card_finset_len` gives the binomial coefficient, including when
\(m=0\).

## Relation to the character formula

The finite calculation supplies the sign orbit used by
`EllipticSum.exists_section` and `EllipticSum.Section.combine` in the
statement module. The double sum models the quotient and inner Weyl sums
combined on p. 71 of Kaletha–Mezo, §6.9, between (6.9.2) and (6.9.5),
pp. 70–72 (`kaletha-mezo-2605-06922-v1-pdf`, SHA-256
`30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`).
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, pp. 195–197,
(ECR) on p. 196 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`),
gives the even orthogonal setting. The binomial count follows from the
Library's model of plane signs. Identifying the assignments with contributing
packet members lies outside this calculation.
