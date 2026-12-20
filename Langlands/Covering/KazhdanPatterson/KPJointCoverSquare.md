# Positive squares on the covering quotient

For continuous spectral data `F` as in `KPJointCoverLines`, define
`ContinuousLineData.mainTerm` by
\[
   m(r)=2r\,\operatorname{lineSum}(F.\mathrm{slope}).
\]
This is the linear term of the continuous period for the empty word.
The lemma `tendsto` subtracts it from the integral of the continuous cell
diagonal on the inverse image of the ordinary cutoff. The limit is
\(\operatorname{lineSum}(F.\mathrm{const})+\pi\sum_i F.c_i(0)\).
Indeed, `DiagonalExpansion.tendsto` evaluates the given expansion, while
`lineRowTruncation_tendsto` at the empty word shows that the error from
truncating both rows tends to zero. This calculation assumes the continuous
line data and that the measure of the omitted sets tends to zero.

`discrete_square` treats two compactly supported continuous convolutions
\(T,J\) on the covering quotient with \(J=TT^*\) and an anti-genuine test
\(f\) for \(J\). Assume compatible measures, measurable compact ordinary
cutoffs \(B_r\) whose complements have measure tending to zero, and
continuous line data for \(J\). Suppose that eventually
\[
  \operatorname{Re}\bigl(\operatorname{coveringPeriod}(f,B_r)-m(r)\bigr)\le c
\]
for some fixed real number \(c\). Then the discrete compression of \(T\)
is Hilbert–Schmidt and that of \(J\) is trace class.

To prove this, pull the operators back through the quotient isometry.
`HasPeriodRows.square_limit` computes the cell diagonal of the full square
as the squared norm of a convolution row. Its integral is the full covering
period. Subtract the continuous cell limit, which is the inner product of
the two spectral rows. Anti-genuineness and commutation with the discrete
projection identify the difference operator as the square of the discrete
compression. The continuous limit gives an eventual lower bound after
subtracting the same linear term. Hence the integral of the difference
has bounded real part from above. The positive cell criterion from
`KPJointPositiveCells` gives the Hilbert–Schmidt conclusion, and the product
of two Hilbert–Schmidt operators is trace class.
