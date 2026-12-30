# The weighted character map in rational height coordinates

`rationalPhiStatement` proves [`RationalPhiStatement`](RationalPhi.md) with the supplied
tempered model, its spectral hypotheses, the two full lattices, a dual
projection, Haar probability on the Levi torus and central equivariance.
The argument specializes the localization and extension argument of
Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§6.4, pp. 132–137. The construction of the distribution family and the
verification of the spectral hypotheses remain separate from this implication.

## The affine support law

Write \(C,D\) for the original ambient and Levi charts, \(e,g\) for the
Levi and ambient coordinates, and \(p(y)=\mathtt{Weighted.leviHeight}\ L.L\ y\).
The Paley–Wiener realization theorem gives trace separation, continuity of
the weighted family and uniform compact realizations. The trace part of
`HeightSupportStatement` applies to the imaginary traces by `SpectralInput`.

In `affine_support`, apply the weighted part of that theorem in the chart
based at the image \(z\) of the Levi origin. With \(c=g(C(z))\) its height is
\(g(C(\cdot))-c\). Apply the multiplier law there to
\[
  b'(w)=b(g^{-1}(w+c)).
\]
By `RationalHeightsStatement`, the cut is exactly the original cut by
\(b\), and \(b'(\mathrm{projectLinear}(x))=b(p(e^{-1}x))\). Thus the
weighted coefficient at \(e(y)\) acquires the factor \(b(p(y))\).
This gives the first conclusion and supplies the weighted support required
by `WeightedCharacterPhiStatement` with the original ambient chart.

## Existence and uniqueness

Let \(A\) be the almost compact map produced by `WeightedCharacterPhiStatement`.
Compose it with `restoreClass` at translation zero. By `HeightCoordinatesStatement`,
the component at \(y\) of the result is the component at \(e(y)\) of \(A\).
For any representative \(\varphi\), this identifies the compact class of
\(\varphi_y\) with that component. The first part of `Spectral.heightCutoff`
computes the coefficient of a compact test as the ordinary trace on its
single slice, since the cut at \(e(y)\) in the new coordinates equals the
cut at \(y\) in the old ones. Cutting \(\varphi_y\) again at \(y\) fixes it.
The defining formula for \(A\) therefore gives
\[
  \tau.\mathrm{trace}(\varphi_y)=J(\tau,y,f_{p(y)}).
\]

For uniqueness, every lattice multiplier \(a\) acts on \(\varphi_y\) by the
scalar \(a(e(y))\). The second part of `Spectral.heightCutoff` gives the
trace of each twist there as the phase at \(e(y)\) times the ordinary
trace. Hence equality of ordinary traces on corresponding slices implies
equality of all twisted traces on them. Compact trace separation applied
to the difference gives equality of their compact classes. Taking each
regular orbital form on the slice at its own height proves equality of
the almost compact classes. This proves uniqueness pointwise. For a
compact input, the ambient singleton multiplier takes value one at the
projected height, so the first conclusion recovers the coefficient on
the entire test. The same argument with slices proves uniqueness of the
compact map independently of extension.

## Levels, evaluations and localization

Uniqueness identifies any selected map with the restored map. `restoreTest`
keeps the representative's underlying function and hence its common level.
Restoration preserves orbital evaluations, and the new orbital height is
\(e(y)\) at an orbit of height \(y\). This transports the input multiplier
law. For a finite Levi multiplier \(b\), use \(b\circ e^{-1}\) in the
compact realization. Its support is finite by injectivity of \(e^{-1}\),
and the level was chosen before the test and multiplier. Computing the
coefficients on compact representatives gives the claimed slice identities.
Conversely those identities, reindexed by the surjection \(e\), let us
apply the comparison for every compact realization and restore its
orbital evaluations.

Finally, on the Levi, a cutoff equal to one at an orbital height leaves
the slice there unchanged. The orbital support law computes the value on
the cut test from that slice. On the ambient group the weighted cutoff
extension for \(A\) at \(e(y)\) applies directly, since the projected
height used to construct \(A\) is \(p(y)\).
