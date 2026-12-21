# The cohomological weight and the elliptic orbital difference

The comparison specializes the relative sign of Kaletha, *Lectures on the
Stable Trace Formula with Emphasis on SL₂*, Example 3.4, (3.5.1), Proposition
3.28 and Example 3.37 (pp. 61, 69–70 and 74–75), to the two orbital integrals
of pp. 58–59. Work with the [geometric action](GeometricOrbit.md) in
characteristic zero over an algebraically closed separable closure $K/F$.
Write $\Gamma=\operatorname{Gal}(K/F)$, $G=\mathrm{SL}_2(K)$,
$T=E^1$ for the quadratic field $E=F(\sqrt d)$ and $I$ for the stabilizer
of the regular base matrix $M_d(z)$ in $G$.

## Transport of cohomology classes

Assume [TransporterStatement](Transporter.md). The map from the trace fibre
to `NormOneH1` supplied there is surjective with rational conjugacy classes
as fibres. It therefore induces a bijection on `matrixClasses z`. Compose
`classesEquiv` with the [stable orbit parametrization](../StableOrbit/ParametrizationProof.md)
to obtain a second bijection, this time to
$$
 D=\ker\bigl(H^1_{\rm lc}(\Gamma,I)\longrightarrow H^1(\Gamma,G)\bigr).
$$
Following the second bijection backwards and the first forwards gives
`normEquiv` from $D$ to $H^1(F,T)$ as sets. To track an arbitrary transporter
$g$, descend its endpoint with `pointEquiv`. Its rational class goes to the
class of $g^{-1}\sigma(g)$ on the kernel side. On the torus side the image
is characterized by `IsTransporterClass` for this same $g$, by the transporter
hypothesis. This proves `exists_normEquiv`, whose witness defines `normEquiv`.

## Weighted integrals

For a relation on torus classes and complex units, `pairedWeight` chooses a
value at the corresponding torus class and extends by zero off $D$ or if
there is no value. Under [ReadsClassSign](Kappa.md), a value exists for each
transporter and every choice has the same complex value. Indeed the class
in that hypothesis satisfies `IsTransporterClass`, so `exists_normEquiv`
identifies it with the image of the given invariant. Thus `pairedWeight_eq`
recovers the sign of the upper right entry relative to the base point.

Assume also `LocalClasses d`, and take a nonnorm $u$. For the
[transported family](GeometricMeasure.md), reindex the sum by `twoClasses`.
Each integral is its matrix integral, and the two signs give
$$
 \texttt{StableOrbit.kappaOrbitalIntegral}=O_0(f)-O_1(f).
$$
This is `kappa_sum`. Multiplying by `baseFactor` gives the full weighted
`orbitSum` in `factor_sum`. The specializations `real_sum` and
`nonarchimedean_sum` use `HasRealNormValue` and `HasTorusValue` at
`quadraticKappa` respectively. Both take `TransporterStatement`,
`LocalStatement` and `KappaStatement` as hypotheses. All these comparisons
use total integrals with supplied measures. Integrability is addressed by
the separate equivalence `family_integrable`.
