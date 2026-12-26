# Restriction, descent and the coset of normalized representatives

`Langlands.Endoscopy.MW.centerCocycle` proves `CenterCocycleStatement`.
The argument works on cocycle representatives with the conjugation
convention of `Data.Cohomologous`. Put
\[
 d_x(t)=t x t^{-1}x^{-1}
\]
for a matrix \(x\) lifting a Weil element.

Two ambient lifts \(x,y\) of a Weil element act identically on \(Z_G\)
because \(y^{-1}x\) belongs to the dual group. Every such element has
a lift in the smaller L-group. Hence, for a continuous function valued
in \(Z_G\), the two cocycle identities are equivalent. The inclusion
of centers follows from the chart and the coroot equations.

Suppose \(t\in Z_M\). On any subgroup of the smaller L-group projecting
onto \(W\), the condition \(d_x(t)\in Z_G\) for all its lifts translates
in the chart to \(t/\gamma(t)\in Z_G\) for every \(\gamma\in\Gamma\).
Surjectivity of \(W\to\Gamma\) and injectivity of the torus embedding
are used here. By `StandardLevi.descent` there is a fixed \(v\in Z_M\)
with \(t v^{-1}\in Z_G\). In the other direction,
\(d_x(t)=d_x(t v^{-1})\), and the ambient center is preserved by the
based action.

Apply this criterion to the smaller L-group when two ambient central
functions satisfy \(b(w)=a(w)d_x(t)\). Replacing \(t\) by \(t v^{-1}\)
gives an ambient coboundary, and independence of the lift proves the
identity throughout the ambient L-group. Restriction gives the converse.

For the datum, write its cocycle as \(a(w)d_x(u)\) using its
cohomology witness. Translating the twisted element by \(u^{-1}\)
gives a representative \(s\) with conjugation law \(s x s^{-1}=a(w)x\)
on \(\mathcal M'\). The commutator for \(ts\) is \(a(w)d_x(t)\)
because \(a(w)\) commutes with \(t\). The section in the datum shows
that \(\mathcal M'\) projects onto \(W\), so the same criterion
applies to this subgroup and yields the asserted coset.
