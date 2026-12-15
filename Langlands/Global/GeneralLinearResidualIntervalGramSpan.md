# Weyl translation factors and finite sums of interval integrals

Write $\chi_y(s)=\exp(-\sum_i s_i y_i)$. For a permutation $\tau$, `weylHeightTest` is the product
$\chi_y(s)\chi_{-z}(s\circ\tau)$ from the conjugated Gram formula. It is holomorphic in the tuple $s$ and its norm depends only on the real parts. Conjugating the product gives
$\overline{\chi_y(s)}\chi_z(-\overline{s\circ\tau})$.

`intervalGramSpan r A` consists of finite sums of `IntervalGramTerm.entry` on pairs of height shifts, requiring $A$ whenever a term has just one interval. The empty sum gives zero, disjoint union adds two expansions and scaling a kernel scales the integral. Membership for the inner products of a family is exactly `HasIntervalGramExpansion`.

`intervalGramSpan_of_weylIntegral` treats a centred interval chart and an integrable kernel $K$ for additive Haar measure on its centre space. Take the complex conjugate of the integral of $K$ times `weylHeightTest` at the chart parameter. By `HeightIntervalChart.exists_parameter_reflection` a fixed permutation $e$ reverses interval slots and realizes negative conjugation on every parameter in the chart. The result is one Gram entry with kernel $\overline K$ and second ordering $e\circ\tau$. The proof uses invariance of the norm under conjugation to check integrability of the new kernel. This is an identity on the centred contour and does not move any contour.
