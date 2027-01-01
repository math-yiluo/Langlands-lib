# The distinguished infinite place as a torus period

For a signed word pair $P$, `archWeightedPeriod` is the value at the
identity class of the periodization of `archAbelDifference` on the
determinant-norm-one diagonal torus. Write $w$ for the selected infinite
place, $V=\sigma(B)$ for the additive volume of its open unit ball,
$A$ for `abelWeightDifference`, and $M$ for `jordanMass`. The volume $V$
is positive by `jordan_ball_volume_pos`.

With the signed cancellation identity, radial model and unitary triangle
hypotheses, `placeDiagonalTerm_arch` gives the value at each ordered
rational pair $t$ when $a=-jV$. In this case `placeDiagonalTerm` at $w$
is $a$ times `archAbelDifference` evaluated at the rational diagonal of
$t$. Indeed `placeDiagonalValue_arch` uses `integral_archTorusWeight_regular`
on regular pairs and `integral_archTorusWeight_scalar` on scalar pairs.
The ordinary scalar kernel satisfies `linear_jordanCancellation`. If the
powered pair is scalar, its common entry is the $n$th power of the first
root entry. Thus the local root exists and `cover_jordanCancellation`
applies to the covering kernel, including when the original entries are
distinct. Summing by `splitPeriodization_mk` gives
`tsum_placeDiagonalTerm_arch`.

For arbitrary coefficients $a,j$, `abelJordan_eq_archWeightedPeriod`
proves, assuming maximal compactness of the Iwasawa compact,

$$
 a A + n j M
 = a\,\texttt{archWeightedPeriod}
 + \sum_{v\ne w}\sum_t \texttt{placeDiagonalTerm}(a,0,t,v)
 + n\left(j+\frac{a}{V}\right)M.
$$

Apply `tsum_placeDiagonalTerm` with scalar coefficient $-a/V$. The
support is finite jointly in the pair and place, so the distinguished
place can be separated from the sum. At all other places the scalar
coefficient has no effect by `placeDiagonalValue`. Restoring $j$ gives
the final term. This identity leaves the relation between the two global
normalizations explicit.
