# Scaling the two-factor unitary root depth set

For a unitary root parameter \((u,v)\), consider the product of the
root depth group at \(r\) and its central depth group at \(s\), with
\(s\leq 2r\). If the trace-one maximum is \(q\), membership in this
product is equivalent to the two inequalities
\(\omega(u)\geq r-q/2\) and \(\omega(v)\geq s\).

A trace-one element attaining the maximum gives a representative
of maximal depth for the first coordinate \(u\). Its second
coordinate has value at least \(2r\) exactly when the first
inequality holds. The difference between \(v\) and that second
coordinate is trace zero, so it is in the central depth group
precisely when the original second coordinate has value at least
\(s\). This is `mem_filtration_mul_centralFiltration_iff`. It yields the
preimage formula `mem_filtration_mul_centralFiltration_map_iff` for an
involution-compatible field embedding \(f\) that scales the valuation
and the trace-one maximum by the same positive factor \(e\). The
parameter \(f(p)\) lies in the product at depths \((er,es)\) exactly when
\(p\) lies in the product at depths \((r,s)\).
`TwoFactorDepthScalingStatement` states this formula with all data
quantified, and `twoFactorDepthScaling` proves it.

The unitary coordinates and the trace-one maximum come from
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
§3.2 and Appendix C §C.4. The registered text is
`kaletha-prasad-2023-bruhat-tits-new-approach` with SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The product criterion follows by factoring off the optimal lift
of the first coordinate.
