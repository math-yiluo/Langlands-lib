# Opposite root factors at a point of a prescribed apartment

The module applies the rank-one valuation argument of T. Kaletha and
G. Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, Lemma 5.3.1, p. 188.
It uses the point parahoric and a comparison of the full chart fixer with
the bounded stabilizer of a point in the apartment of a specified torus.

## The right factor at a point

Let \(x\) be a point of the apartment of a building datum, with relative
root \(\beta\). Suppose \(u\in U_\beta(F)\), \(l,r\in U_{-\beta}(F)\)
and \(lur\) normalizes the split torus. If \(u\) lies outside the
parahoric at \(x\), so does \(u^{-1}\). The depth-zero root filtration
lies in the parahoric by `rootFixer_singleton` and
`rootFixer_le_parahoric`. Hence \(\varphi_\beta(u^{-1})<0\).

`rightFactor_mem_parahoricAt` applies the valuation axiom V 5 to
\(r^{-1}u^{-1}l^{-1}\), giving
\[
  \varphi_{-\beta}(r^{-1})+\varphi_\beta(u^{-1})=0.
\]
Both values are finite. The first is positive, so \(r^{-1}\), hence also
\(r\), lies in the point parahoric.

## Conjugating to the prescribed torus

`Chart.KPFixerAt.fixes_rightFactor` assumes that the full chart fixer at
\(v\) is the bounded stabilizer at \(h\cdot x\), and that the prescribed
torus inclusion is the building torus inclusion conjugated by \(h\),
up to an isomorphism of the tori. Conjugation by \(h^{-1}\) transports
the given root group, its opposite, and the normalizer to the corresponding
groups of the datum. This uses `relativeRoots_image_of_transport`,
`rootGroupPoints_transport_iff` and `mem_normalizerPoints_transport_iff`.

An element whose conjugate lies in the point parahoric at \(x\) fixes
\(v\), by `parahoricAt_le_compactStabilizer` and
`conj_mem_compactStabilizer`. If the middle root point moves \(v\), its
conjugate therefore lies outside that parahoric. Apply the preceding
result to the transported triple and return to the chart to conclude that
the right factor fixes \(v\).
