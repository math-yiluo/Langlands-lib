# Invariant orbital forms on the real cones

Let \(x^2=\varepsilon^2=1\). For smooth compactly supported group tests
write \(C_{x,\varepsilon}\) for `Cone.form`, the integral with density
\(dy/\lVert y\rVert_2\) in the plane coordinates of `RealCone`.
`form_eq_of_eqOn` says that only the values on the conjugacy class of
\(\left(\begin{smallmatrix}x&\varepsilon\\0&x\end{smallmatrix}\right)\)
enter this integral. It applies `RealConeOrbit`'s `ae_isConj` away from
the null vertex.

`realConjugation g` sends \(f\) to \(\delta\mapsto f(g^{-1}\delta g)\).
The conjugation homeomorphism preserves compact support of the pullback.
In the four ambient matrix coordinates the map extends to a polynomial
map, so pullback also preserves smoothness. For any Haar measure on
\(\mathrm{SL}_2(\mathbb R)\), `groupOrbit_realConjugation` uses right
translation by \(g\) in the group integral and `sl2_rightInvariant`.

`form_eq_of_germ` uses equality of the group integrals on the embedded
norm-one torus sufficiently near \(z_0=x+0\eta\) on the side
\(\varepsilon\operatorname{im}(z)>0\). It gives equality of the two tests'
\(C_{x,\varepsilon}\) values. Indeed, multiply by
\(|\operatorname{im}(z)|\), apply `tendsto_groupOrbit` and cancel the
positive plane measure scale. The one-sided filter is nontrivial by
`side_neBot`. Thus `form_conj` gives
\[
 C_{x,\varepsilon}(f(g^{-1}\,\cdot\,g))=C_{x,\varepsilon}(f).
\]

For conjugation by \(\operatorname{diag}(-1,1)\), `form_reflection`
gives \(C_{x,\varepsilon}(\operatorname{realReflection} f)=C_{x,-\varepsilon}(f)\).
On the positive side `groupOrbit_dilate` carries the group integral to
the other representative, whose limit is `tendsto_scaled`. The reverse
identity follows by involutivity. For both conclusions one may use the
auxiliary torus of radicand \(-1\) and any fixed Haar measure. Neither
choice occurs in the resulting identities. These are consequences of
the elliptic limits and do not fix a measure on the Jordan centralizer.
