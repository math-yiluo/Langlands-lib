# Weighted Siegel measures on finite central coverings

Let \(G\) be an affine group scheme locally of finite type over a number
field \(F\). Let \(E\) be a topological group with a finite central covering
\(\pi:E\to G(\mathbb A_F)\) and a homomorphic rational lift \(\sigma\).
Use the covering Haar measure that defines `coverRightConvolution`.
Properness and surjectivity imply that its pushforward under \(\pi\) is
adelic Haar measure up to a positive scalar, `coverHaarScalarFactor`.

For a closed affine parabolic datum with an Iwasawa compact subgroup,
the inverse image of the chosen rational parabolic fundamental domain
is a Borel fundamental domain for the rational lift of that subgroup.
Existence and uniqueness of representatives follow by projecting to
the linear group and lifting the unique rational multiplier. The
`coverFrameMeasure` restricts covering Haar to this domain and
multiplies by the pullback of the chamber density. Its pushforward
by the covering rational quotient map defines `coverAutomorphicMeasure`.

For a continuous log weight and a Borel height region, π pushes the
covering frame measure to the linear frame measure times
`coverHaarScalarFactor`. Restriction to the inverse image of a Borel
set and multiplication by a pulled-back measurable density both
commute with this pushforward. The square of group and rational
quotient maps commutes, so the induced rational quotient projection
pushes `coverAutomorphicMeasure` to the linear automorphic measure
times the same scalar.

This is the covering measure comparison for the weighted norms in
Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*,
§7.4, printed p. 215. It uses the chosen Haar measures and Borel
fundamental domain from the linear construction and the rational
splitting of Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein
Series*, I.1.3 (1).
