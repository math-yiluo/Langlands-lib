# Absolute convergence and inversion for the proper terms

`ProperTraceStatement` isolates the proper terms of the height-zero formula in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, pp. 1204–1206. It gives analytic conditions sufficient for this part of
the formula. The trace norm bounds and absolute convergence are additional
conclusions of this reduction.

Fix a finite proper family, its induction data, a height slice, adelic levels
and a finite set of finite places $V$. Assume `CanonicalDiscreteTraceClass`
for each inducing Levi. The group itself needs no discrete trace estimate.
Use any `CompactTest`, a smooth compactly supported adelic test with an open
finite left stabilizer. Its stabilizer may differ from the selection level.

Choose a family of labels distinguished by the infinitesimal character and
the values on the away group, and a member $s$ of this family. Assemble the
proper terms at $s$. For each regular pair, `piDisc` at the varying labels has
trace-class proper compressions at every frequency. Their traces are measurable
and the trace norms have integrable majorants with summable integrals across
labels. In particular the integrals of the absolute traces are summable.

At $s$ the trace integrated over the dual height space equals the trace of
the trace-class compression `fibreOp` for the normalized test at height zero.
The constructed transfers realize the prescribed maps and the returns are
standard. For every realization satisfying those conditions, `mwSum` is
integrable and its integral is the finite sum of these fibre traces weighted by
`LeviDatum.coefficient`. This is an identity for the proper terms alone.
