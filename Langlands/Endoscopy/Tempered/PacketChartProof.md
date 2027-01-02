# Restricting ordered orbital equations to connected tests

`Langlands.Endoscopy.Tempered.packetChart` proves
[`PacketChartStatement`](PacketChartStatement.md). It assumes the ordered
orbital description of matching on supported tests and `ComponentRows`
for the source and both target factors. The identity component of each
local group \(L\) here is its specified open subgroup `L.identity`.

## Restriction of a row

Transport a test \(f\) along the coordinates \(c\) and extend by zero to
the full group. A term whose representative \(x\) lies outside the
identity component vanishes on this extension. Indeed, if
\(z^{-1}xz\) belonged to that subgroup for a conjugator \(z\) in the
subgroup, conjugating back would put \(x\) in it too.

For a paired term, pull the orbit function back along the quotient
homeomorphism in `Moved`. At the class of \(z\) the argument of the
extended test is
\[
  (w^{-1}c(z))^{-1}(w^{-1}c(y)w)(w^{-1}c(z))
  = c(z^{-1}yz).
\]
Thus the pullback is the ordinary orbit function of \(f\). The full term
supplies integrability by `OrbitTerm.integrable`. Since the homeomorphism
is a measurable equivalence and carries the ordinary quotient measure to
the full term's measure, `moved_integral` obtains integrability on the
ordinary quotient and equality of the two integrals. Applying this to
each representative gives `ChartRows.Converges` in `restrict_rows`.
The same lemma reindexes the finite sum along the injection in
`ComponentRows` using `Fintype.sum_of_injective`, the vanishing off its
image and the equality of weights on it.

## The ordered product

`packetChartInCoordinates` applies `restrict_rows` to all three groups.
For a source isomorphism \(b:G\to P.H\) this uses the test
\(f\circ b^{-1}\) on the connected source. The extended source test and
extended product test satisfy the support assumptions, so matching is
equivalent to the original ordered equations. On a pure tensor the
product extension agrees with the tensor of the two separate extensions.
This follows pointwise by considering membership in the two subgroups.
Finally `SchwartzBruhat.exists_tensor_expansion` writes any product test
as a finite sum of pure tensors. For \(s=\sum_i x_i\otimes y_i\),
linearity, `Distribution.tensor_apply_tensor` and the three row
identities turn the ordered equations into
\[
  \operatorname{ordinarySum}(T,\gamma,f)
  = \sum_i \operatorname{ordinarySum}(A,\gamma,x_i)
           \operatorname{ordinarySum}(B,\gamma,y_i)
  \qquad\text{for every }\gamma.
\]
By `as_distribution` the right side is precisely the tensor product of
the two ordinary distributions evaluated on \(s\). Specializing \(b\)
to the identity gives `packetChart`.
