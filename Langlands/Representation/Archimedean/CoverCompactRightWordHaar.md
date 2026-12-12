# Compact right word derivatives and Haar integration by parts

For the lifted maximal compact group \(K\), `coverCompactRightWordDerivative`
applies successive derivatives to right translation orbits in the supremum
norm on \(C(K,V)\). A canonical right word is obtained by differentiating the
word that remains after deleting its first letter. The family of continuous
derivatives in `CoverCompactDerivativeWords` identifies these derivatives for
functions smooth along the lifted compact one-parameter subgroups.
Concatenation of words gives composition. Right word derivatives of smooth
functions are smooth, are linear in the input, and commute with compact left
pullbacks.

For a complex inner-product space \(V\) and a finite right-invariant Borel
measure \(\nu\), let \(J\) send a continuous function into \(L^2(K,\nu;V)\).
With \(D_w\) denoting the right word derivative,
`inner_toLp_coverCompactRightWordDerivative` proves
\[
\langle J D_w u,J v\rangle
=\langle J u,J((-1)^{|w|}D_{w^{\mathrm{rev}}}v)\rangle .
\]
The right invariance of \(\nu\) makes the pairing of the simultaneous right
translates constant. Differentiating this constant in \(L^2\) gives the
single-letter identity. Iterating that identity and using concatenation
gives the reversal and the sign.
