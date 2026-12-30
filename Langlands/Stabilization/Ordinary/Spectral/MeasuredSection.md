# Choosing representatives for fibre integration

This is an auxiliary measure construction for level character integration
in the setting of Arthur, *A stable trace formula I*, §3, pp. 38–39
and §6, pp. 88–89. `ProductFibres` uses left translates \(s(x)H\).
The quotient integration convention averages over \(Hg\). Inversion
relates the two conventions.

Let \(G\) be a locally compact second countable Hausdorff group with
bi-invariant Haar measure \(dg\), and \(H\) a closed normal subgroup
with a specified left Haar measure \(dh\). With the Borel structures,
`MeasuredSection.exists_of_normal` gives a measurable map
\(s:H\backslash G\to G\) and a sigma-finite measure \(d\nu\) such that
\[
 Hs(x)^{-1}=x,\qquad (x,h)\mapsto s(x)h
 \quad\text{takes }d\nu\,dh\text{ to }dg.
\]
The representatives invert the coset labels. Both Haar normalizations
are fixed, with the choice of base measure absorbing the relative scale.

The proof obtains right invariance on \(H\) by normality and chooses a
compatible quotient measure. Second countability and local compactness of
the quotient give sigma-finiteness by regularity. The measurable orbit
section theorem supplies representatives \(r(x)\) of the left cosets.
Apply the quotient integration formula to \(g\mapsto f(g^{-1})\) for
nonnegative measurable \(f\). Inversion preserves both Haar measures,
so the inner average is the integral of \(f(r(x)^{-1}h)\) over \(H\).
This proves the measure identity with \(s(x)=r(x)^{-1}\).
