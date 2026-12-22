# An intrinsic criterion for exchanging support quotients

In AGIKMS §4.3, pp. 84–86, the twist exchanges enlarged spaces of
regular sections and the kernels of evaluations. The following linear
argument identifies the properties of the original support filtration
that are equivalent to the existence of such evaluation domains on the
quotient space.

Write $U_i$ and $L_i$ for the upper and lower steps of the $i$th grade.
For involutions $T$ on the space and $\tau$ on the indices,
`SupportExchange` asks for two properties.

* If $x\in U_i$ and $Tx\in L_{\tau i}$ then $x\in L_i$.
* Every $x\in U_i$ has a correction $y\in L_i$ with
  $T(x-y)\in U_{\tau i}$.

`SupportExchange.domains` uses $U_i+T^{-1}L_{\tau i}$. The quotient
projection on the first summand agrees with zero on the intersection
by the first property. Gluing the two maps gives an evaluation.
The second property puts the transform of each upper step in the
partner domain. The kernel is $L_i+T^{-1}L_{\tau i}$ and is exchanged
with the partner kernel.

Conversely `QuotientDomains.simultaneous` lifts a grade vector to the
original upper step with transform in the partner upper step, using
`PairedFlag.lift`. Subtracting this lift gives the correction.
Injectivity on the grade gives the first property, proving
`QuotientDomains.exchange`. Applying two choices of evaluation to
the same simultaneous lift gives `QuotientDomains.move_unique`.
This criterion leaves the comparison of fixed induced pieces separate.
