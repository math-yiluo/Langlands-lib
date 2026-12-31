# Trace with an operator on section values

`PointwiseTraceStatement` extends the compact kernel computation of
`InductionTrace` at the zero twist. Fix a twisted Schwartz–Bruhat test on the
ambient group. There is an open level depending only on the test and the
parabolic chart. At any finer open level let `i` identify `H` with the full
fixed space of normalized induced sections, and let `j` embed `V` in the
inducing representation. Assume the integrated twisted actions of the test and
its normalized constant term factor as `i U` and `j W` respectively.

Suppose evaluation at every compact point on `i H` factors as `j q(k)`, and
`q(k) T = T' q(k)` for endomorphisms of `H` and `V`. Then
\[
  \operatorname{tr}_H(T U i) = \operatorname{tr}_V(T' W j).
\]
The level is chosen to fix the columns of the induction kernel. Its compact
diagonal gives the normalized constant term with the twisting character. In the
finite sum for the induced operator, cyclically moving evaluation through the
trace transfers the inserted operator to the value space. This is the trace
calculation needed when the chamber operators for a Levi face act on section
values.
