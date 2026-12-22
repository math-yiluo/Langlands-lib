# Degrees of sections expressed in line frames

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.9.5
(printed pp. 69–70), replaces the sum of the geometric discriminant orders
by the degree of the discriminant divisor. The line bundle in this step is
the tensor power of the twisting line indexed by **all** roots.

## Curve statement

Let \(X/k\) be smooth of relative dimension one, proper and geometrically
connected. Let \(D\) be a line bundle on \(X\), let \(\Omega\) be
algebraically closed over \(k\), and write \(Z=X_\Omega\).
`LineFrameSection D Z n` assigns a function to every test over \(Z\)
equipped with a frame of \(D\). The functions commute with restriction and
transform by the \(n\)-th power of the frame ratio. These are the coordinate
rules for a section of the pullback of \(D^{\otimes n}\).

For each geometric point \(x\), choose a series \(s_x\) of the section
in some frame on a formal disc there. `HasSeries` requires an actual disc
and frame with the given evaluation. Suppose all \(s_x\) are nonzero and
the finite set \(S\) consists exactly of the points of positive order.
`LineFrameDegreeStatement` asserts

\[
  \sum_{x\in S}\operatorname{ord}(s_x)=n\deg_X D .
\]

This is the general curve fact used in the degree computation. It is the
zero divisor degree formula in coordinates, together with additivity of
degree under tensor product and invariance under field extension. The
degree on the right is the Euler characteristic degree `Curve.degree`
over the original field. The statement covers weight zero.

## Specialization to the discriminant

`discriminantSection` takes the discriminant function `ToralTwist.value`
in each line chart of the parameter. Naturality follows from restriction of
the chart and pullback of functions. The dilation law `E.weight` gives the
frame change formula with exponent `Nat.card I` for root index type `I`.

`discriminantSection_hasSeries` identifies its formal series at \(x\) with
the value of `rootDiscriminant` on any `IsSectionArc` at \(x\). The proof
uses the outer chart identity for the discriminant map, evaluates the
polynomial coordinate via the affine spectrum isomorphism, and uses
compatibility of the root product with scalar extension. Restriction along
the identity field map recovers the original disc.

`cameralDiscriminantDegree` applies the curve statement to these series.
`cameralConductorDegree` then converts an equality
\(2d+\sum_{x\in S}c_x=\sum_{x\in S}\operatorname{ord}(s_x)\) to

\[
  2d=\#I\deg_X D-\sum_{x\in S}c_x .
\]

Both degree conclusions take `LineFrameDegreeStatement` as an explicit
argument. The latter calculation only uses the supplied numerical equality.
In the application, `cameralDiscriminantSum` supplies this equality with
\(d\) the cameral defect and \(c_x\) the inertia codimensions, as well as
the support and nonvanishing hypotheses. No bound on \(\deg_X D\) enters.
