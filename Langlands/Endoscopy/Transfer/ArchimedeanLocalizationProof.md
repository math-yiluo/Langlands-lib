# Patching the archimedean matching equations

`Langlands.Endoscopy.Transfer.Archimedean.localization` proves
[LocalizationStatement](ArchimedeanLocalization.md) using `OrbitalStatement` for absolute integrability upstairs and
`MatchingStatement` for independence of representatives. All cutoffs act
on the raw integrals, so no change of Haar measures or discriminants occurs.

## Combining local solutions

For each row \(\delta\), write \(r(\delta)\) for its target parameter
and \(L_\delta\) for its stable orbital integral. Absolute convergence
gives linearity of \(L_\delta\) by `integrateForms`. A smooth multiplier
\(m\) on the target parameter space acts on auxiliary tests by
\[
 g(y)\longmapsto m(\mathrm{tgt}(\pi y))g(y).
\]
It preserves equivariance because the projection kills the central kernel.
It also preserves compact support modulo that kernel. The parameter at
every conjugate of every stable representative is \(r(\delta)\), so
the new integral is \(m(r(\delta))L_\delta(g)\). This uses `orbitScale`,
which checks the integrand on coset representatives, including the case
where a character fails to descend.

Fix the required values \(w(\delta)\). The induction property of a set
\(A\) of parameters is that some smooth \(m\), equal to one on \(A\),
and some test \(g\) satisfy \(L_\delta(g)=m(r(\delta))w(\delta)\)
on **all** rows. A local solution gives the property on a neighborhood
by multiplying by a smooth bump supported inside the region of agreement.
For two sets with witnesses \((m,g),(n,h)\), use
\[
 (m+(1-m)n,\; g+(1-m)h)
\]
on the union, with the same pullback convention for multiplying tests.
`IsCompact.induction_on` now gives the property on the compact bound for
the parameters where \(w\ne0\). This solves all rows at once. Conversely,
a global solution works in every germ, and the target parameter image of a
compact bound on its projected support bounds the nonzero values.

## Cutting off on the source

Under `CompactOver`, the image of the compact support of the source test
under the source parameter gives a compact bound on the target side. In
fact a contributing rational orbit must meet the support. For a target
parameter \(t\), choose a smooth bump on the source parameter space equal
to one near \(n(t)\) and supported in the prescribed neighborhood. Pull it
back to the source and multiply the source test. Continuity of the norm
and the parameter identity at related pairs imply that every summand is
unchanged on rows close to \(t\). The local solution for the cut-off test
therefore works for the original test, and the first criterion gives a
matching test. Conversely, if every source test admits a matching test,
the local condition holds at each \(t\) with the whole source parameter
space as the neighborhood, since a global solution works in every germ.
