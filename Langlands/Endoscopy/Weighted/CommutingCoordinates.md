# Uniform comparison in Lie coordinates

Let \(G\) be smooth, connected and affine over a valued field \(F\).
Choose natural finite Lie coordinates \(c\), and let \(x\) have full
centralizer a maximal torus. `uniform_integralCoordinates` gives
\(a\in F^\times\), \(|a|\le 1\), with the following property over every
valued extension \(K/F\) in the same universe.

Suppose \([x_K,w]=0\) and \(|c_i(w)|<|a|\) for every \(i\).
Then for every \(g\in G(K)\), the coordinates of \(\mathrm{Ad}(g)x_K\)
are all integral if and only if the coordinates of
\(\mathrm{Ad}(g)(x_K+w)\) are all integral.

Choose a closed linear embedding of \(G\), whose differential is injective
over the algebraic closure. Use the radius from `uniform_excludesPair`
for this representation. Suppose \(y=\mathrm{Ad}(g)(x_K+v)\) is
integral, where \(v\) is small, and \(w\) is small and commutes with
\(x_K+v\). If \(\mathrm{Ad}(g)w\) has a nonintegral coordinate, let \(t\)
be the reciprocal of a coordinate of largest absolute value. Then
\(|t|\le 1\) and \(z=t\,\mathrm{Ad}(g)w\) is integral with a coordinate
equal to one. The bracket is preserved by conjugation. Invariance of
characteristic polynomials gives the excluded configuration with errors
\(v,tw\). Hence \(\mathrm{Ad}(g)w\) is integral.

Apply this argument with \(v=0\) in the forward direction and \(v=w\)
in the reverse direction. Add or subtract the integral conjugated
difference to conclude.
