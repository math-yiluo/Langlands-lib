# A second difference factor of the exponential

For an element \(X\) of a real Banach algebra, put \(P(X)=\int_0^1\exp(tX)\,dt\). The definition `secondExpDifferenceFactor` gives the smooth function

\[
K(X)=\int_0^1 tP(tX)\,dt.
\]

Both integrals depend smoothly on \(X\). The map \(X\mapsto(t\mapsto tX)\) into continuous maps on the unit interval is bounded linear, pointwise composition by a smooth map is smooth there, and multiplication by the fixed weight and integration are bounded linear.

Integrating \(\exp(tX)-1=tX P(tX)\) gives \(P(X)-1=XK(X)\). Applying this identity also at \(-X\) gives the product difference formula

\[
1-P(X)P(-X)=X\bigl(K(-X)-K(X)P(-X)\bigr).
\]
