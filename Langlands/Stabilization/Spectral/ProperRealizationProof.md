# The finite proper Levi index and its parabolic geometry

`properRealization` proves [`ProperRealizationStatement`](ProperRealization.md) for the proper Levi terms of the discrete trace in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1204–1206. Given induction data with `HasCommonIwasawa`, it applies to any normalized datum with a geometric twist and a continuous character trivial on the rational points.

## Proof of the realization

The proof applies `properRealization_of` to four results.

1. `geometricFamily` gives a family covering every proper rational Levi image up to rational conjugacy, with a unique index for each class. It supplies a source parabolic and the transports to the target parabolics for the regular twisted classes.
2. `leviHeightAction` converts proper inclusion of each rational Levi image into `LeviDatum.IsProper`. For each twisted normalizer element \(u=d\theta\), it gives a unique compatible action on the real heights. The fixed part of \(\mathfrak a_G\) is the twisted central height space. Absence of nonzero fixed vectors modulo this space is equivalent to nonvanishing of \(\Delta=\det(u-1\mid\mathfrak a_M/\mathfrak a_G)\).
3. `leviWeylCount` puts the semistandard conjugates of the standard representative in one orbit under the rational normalizer of the maximal split torus. Write \(k\) for `orbitSize` and \(w(M)\) for `normalizerOrder`. The order formula \(|W_0^G|=k\,|W_0^M|\,w(M)\) and positivity of the ambient Weyl order force the rational normalizer quotient to have nonzero `Nat.card`, hence to be finite.
4. `properFiniteness` gives finiteness of the family and, with `leviWeylCount`, of all its regular class sets. This allows a Levi with no regular classes.

For \(\Delta\ne 0\), the reduction takes the regular class of \(d\) and applies [`properCoefficient`](ProperCoefficientProof.md) with \(d\) itself as representative. The same order formula gives
\[
  0 < \mathrm{mwWeight}
    = \frac{1}{w(M)\,|\Delta|}
    = k\,\frac{|W_0^M|}{|W_0^G|\,|\Delta|}
    = k\,\mathrm{arthurWeight}.
\]
Thus the class coefficient uses the reciprocal of the multiplier \(w(M)\) printed on p. 1205. The central determinant factor on p. 1206 enters separately in the normalized test. The comparison concerns the weights alone.

## Starting from the group

`properGeometry` takes a connected reductive group over a number field with the affine and locally finite type hypotheses of the adelic construction. `smoothDimension_spec` supplies the relative dimension. The first part of `inducingSources` chooses induction data with that dimension and a common Iwasawa compact subgroup before any twist is specified.

For every normalized datum with geometric twist and continuous character trivial on the rational points, `properRealization` then supplies the finite family and properness of each Levi. This gives `ProperFamily.geometry`, the `StandardTermsGeometry` of the chosen parabolics, Levi images, radicals, transports and characters. `ProperFamily.geometry_conjugate` proves the conjugacy condition for the radicals. No choice of a list of regular elements enters the hypotheses. The construction supplies the geometry used by `RealizedStandardTermsStatement` and leaves its analytic inputs separate.

## The diagonal Levi over the rationals

`glTwoProperRealization` uses `glTwoFamily` to choose a measured pair of Borels for \(\mathrm{GL}_2/\mathbb Q\). For a normalized datum with trivial \(\omega\) and either the identity or the pinned inverse transpose, this gives a family indexed by `Unit` whose Levi image is the rational diagonal subgroup and whose radical is the given unipotent image. Rewriting by the equality of Levi images transports proper inclusion and the two-coset description of the normalizer to the family's own inducing parabolic.

The proof applies [`glTwoCoefficient`](GLTwoCoefficientProof.md) with `leviHeightAction` to that parabolic. The Weyl order is two. The identity representative has determinant zero, while the exchange has determinant \(-2\). The latter value makes the exchange class regular, and every regular class has that same underlying twisted class. Its coefficient is \(1/(2\cdot 2)=1/4\) in both cases, before the central factor in the normalized test.
