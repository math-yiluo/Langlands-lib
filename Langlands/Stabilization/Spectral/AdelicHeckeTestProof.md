# Comparison by transposing compact translates

`adelicHeckeTest` proves `AdelicHeckeTestStatement`. This implements
the comparison of the two descriptions of compact finiteness in
[`Global.Hecke`](../Global/Hecke.md) for the test spaces of X.5.3–4.

Let \(u(x,k)\) be a function of two variables. If the functions
\(k\mapsto u(x,k)\) all belong to a finite-dimensional space \(W\),
then the functions \(x\mapsto u(x,k)\) lie in the image of its dual
under the map
\[
  \ell\longmapsto \bigl(x\longmapsto \ell(u(x,\cdot))\bigr).
\]
Indeed, take \(\ell\) to be evaluation at \(k\). This proves finite
dimensionality of the column span, and interchanging the variables
proves the converse.

Apply this argument to \(f(xk)\) and \(f((xk)^{-1})\) with \(k\)
in the common compact at infinity, using the infinite insertion into
the adelic group. The second expression is \(f(k^{-1}x^{-1})\).
The Hecke bound thus supplies both finite translate spans. Its open
finite level supplies the extra left invariance required of an adelic
test. In the other direction, sum the two coefficient spaces and
intersect the left and right stabilizing levels with the specified
finite compact open. For trivial central subgroup the equivariance
law is automatic and compact support modulo that subgroup is ordinary
compact support.

Finally `IsUnitOff.biInvariant` checks both translation identities for
the omitted unit. Multiplication on either side by an element of the
outside subgroup preserves the indicator of the omitted compact opens
and fixes every displayed coordinate. This gives the assertion at level.
