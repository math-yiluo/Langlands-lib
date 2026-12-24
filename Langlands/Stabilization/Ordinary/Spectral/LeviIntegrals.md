# Levi rearrangement for spectral integrals

Arthur, *A stable trace formula I*, §10, pp. 143–144, reduces the comparison
of (10.19) and (10.20) to the argument of Theorem 10.1. On p. 134 that
argument counts pairs of a group and a Levi, then combines the extensions
of each Levi datum in (10.8). This module derives the integral version of
that step from `Geometric.LeviExtensionSumStatement`.

`LeviIntegrals` equips each index space for a star Levi \(R\) and datum
\(d\) with a measure. Write \(b\) for `coeff`, \(v_e\) for `value` at an
extension \(e\), and \(c_e\) for `extensionWeight`. The data `integrated`
keep the same finite outer indices and weights. For each extension they use
a single index with coefficient one and value
\(\int b(\phi)v_e(\phi)\,d\mu_{R,d}(\phi)\). Thus `supported` is automatic
for the orbit count. The original index spaces need no finiteness condition.

`Absolute` requires integrability of every product \(b v_e\).
`Absolute.integrable` and `Absolute.integral_B` use the finite extension
sum to give integrability and the integral of \(b B\), where
\(B(\phi)=\sum_e c_e v_e(\phi)\). `total` sums such integrals with the Levi
ratios and datum weights. `total_sub` distributes subtraction when both
weighted families are integrable.

`Absolute.rearrange` applies the geometric statement to the singleton
indices. The pair classes must identify the individual weights and compare
the auxiliary values **after integration**. Given the expansions over the
prime Levis, the weighted sum of the gaps then equals `total` at \(B\).
`InvariantInduction.Diagram.Series.proper_integral` applies this to the
recursive proper term. The row and lower vanishing hypotheses allow the
use of any specified family of matching tests. In particular the series
can be a difference of two recursive series. The arithmetic realization
of the data, the pair comparisons, lower expansions, convergence, and
the geometric statement remain hypotheses. The comparison with spectral
transfer and the identification of the principal term are separate steps.
