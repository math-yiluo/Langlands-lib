# Comparison of weighted unit cosets

Fix a local Lie family \(U\) over \(F\) and a second family over a
finite Galois extension \(K\) inside the inertia fixed field in the
separable closure of \(F\). Suppose the two Levi pairs are identified
over \(K\), their torus coordinates are aligned and the identification
of ambient groups extends to the integral models. Use standard compact
normalizations on both sides.

Let \(c,c'\) be rational classes whose chosen ambient representatives
correspond under scalar extension followed by conjugation by the image
\(r\) of a rational point of the upper Levi. Assume that scalar extension
preserves orders, that \(\sigma\) generates \(\operatorname{Gal}(K/F)\),
and that the degree \(N\) is one modulo the period of the torus chosen
by `stabilizerTorus` for \(c\).

`LocalLieFamily.cosetComparison` gives a `LieSumData.UnitCosets.Comparison`
at degree \(N\) for the normalized cosets of \(c,c'\). The translation
group depends only on the base class, and the finitely generated
subgroup of \(\mathbb C\) containing the upper weighted units depends
only on the base family.

The subgroup `weightModule` is chosen by `LocalLevi.exists_fg_weightedUnit`.
The alignment identifies each lower rational character in the upper
torus coordinates by `TorusAlignment.restrict_character`, so this
bound applies to all the upper weights.

For the comparison, `StabilizerTorus.lattices` gives compatible
translations, using `RationalLie.ord_conjugate` for the Galois invariance
of orders. Smoothness and connectedness of the special fibre allow
`FiniteIntegralCosets.frobeniusLift` to identify the lower cosets with
the fixed cosets of the transported action of \(\sigma\). In upper
coordinates the coset map sends \(g\) to \(r E_{\rm pt}(g)\).
On representatives, `TorusAlignment.weightedUnit_galois` proves
invariance of the upper weight, and `TorusAlignment.weightedUnit_conjugate`
proves that its restriction equals the lower weight. The two
equalities pass to the cosets by `UnitCosets.weight_mk`.
