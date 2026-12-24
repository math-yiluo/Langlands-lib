# Detecting the squared χ-parameter from elliptic SL₂ transfer

Let \(F\) be a nontrivially normed field of characteristic zero, let
\(E=F[\sqrt d]\) be quadratic, and write \(T=E^1\) and \(H(x)=x/\bar x\).
Use the root \(+2\) and the conventions of `Chi` for Kaletha, *Lectures on
the Stable Trace Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75.
For the passage from the root cover to auxiliary data we use `Auxiliary`,
which specializes the common pullback of Kaletha, *Covers of reductive
groups and functoriality*, Proposition 4.5.1 and Remark 4.5.2. The criteria
below are consequences of the explicit rank-one formulas.

Given `IsChi d χ` and a character \(\theta\) of \(T\), `comparisonQuotient`
is the character
\[
  q(z)=\theta(z)/\chi(z)^{-1},\qquad
  q(H(x))=\chi(x)^2\theta(H(x)).
\]
The second identity follows from `IsChi.parameter`. Thus the parameter
condition on all of \(E^\times\) is equivalent to \(q=1\) on the regular
locus of \(T\). Indeed, \(H\) is surjective. If \(z\) has zero imaginary
coordinate, both the Cayley point \(w\) at \(1\) and \(zw\) have nonzero
imaginary coordinate. Multiplicativity then gives \(q(z)=q(zw)/q(w)\).

## Factor comparison

Assume `LocalClasses d`. Keep the two scalars \(s,t\) in the pinned
formula and the auxiliary character \(\rho\) fixed. Replacing the inverse
restriction of \(\chi\) by \(\theta\) multiplies `pinnedClassical` by
\(q(z)\), including on nonmatching elements where the factor is zero.
`pinnedAuxiliary_comparison_iff` says that the auxiliary factor equals the
root factor times `auxiliaryMu` on every matching pair on the common
pullback if and only if the parameter condition holds.

For necessity, take any regular \(z\), a Hilbert lift of \(z\), the root
section at \(z\), and the matching matrix `embed d z`. The class sign is
one there. The remaining norm weights and the character value are nonzero,
so comparison with the inverse restriction cancels to \(q(z)=1\).
Sufficiency is `pinnedAuxiliary_comparison`.

## Detection by one orbital transfer

For a lift \(y\) the same change of character multiplies the entire
`auxiliaryOrbitSum` by \(q(H(y))\), as both rational classes acquire this
factor. Fix regular orbit measures, an absolute value, and a scalar \(L\)
with \(L^2=\kappa(-1)\). Suppose `Transfers` holds from \(f\) to \(g\)
and \(g(z)\ne0\) at every regular \(z\). Then
`transfersAuxiliary_comparison_iff` says that `auxiliaryLift ρ g` transfers
from \(f\) for \(\theta\) if and only if the parameter condition holds.
For the inverse restriction the equality follows by passing through root
transfer. Comparing the two orbital sums at \(H(y)=z\) now allows
cancellation of \(g(z)\rho(y)\). This argument uses no nonvanishing
assumption on singular values.
