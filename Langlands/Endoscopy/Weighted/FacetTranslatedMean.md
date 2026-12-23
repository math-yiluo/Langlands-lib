# Height averages after a left translation

This module extends the averages `outerMass` (`FacetHeightLaw`), `mean`
(`FacetMean`) and `kernelTest` (`FacetKernelMean`) to heights taken after a fixed left translation. It is used in the cell
computation of Waldspurger, *Endoscopie et changement de caractéristique,
intégrales orbitales pondérées*, §5.3(3)–(9). There an element \(l\) of the
Levi is written \(l = q\,y\,n\), with \(n\) a fixed integral representative of
a double coset. The height of the face parabolic is then evaluated at
\(n x\) for \(x\) in the averaging compact \(K\). The compact itself is not
moved. Only the height is translated.

## The translated joint law

Fix a parabolic `J` with height \(H_Q\), a compact `U` with an inclusion `i`
into an enclosing compact, and \(n\) in the rational points of the group.
Let \(\rho(x)\) be the permutation of the enclosing grade induced by
\(x \in K\). Then `translatedMass J U i d n H σ` is
`J.Q.jointHeightMass U.compact.K n (i.action d) (J.L.eval t e H) σ`, the
normalized Haar measure of

\[
 \{x \in K : H_Q(n x) = H,\ \rho(x) = \sigma\}.
\]

- `translatedMass_one`: for \(n = 1\) this is `outerMass`.
- `translatedLabel` is the map \(x \mapsto (H_Q(n x), \rho(x))\) on \(K\).
  `locallyConstant_translatedLabel` shows it is locally constant: the height
  is locally constant (`LocalParabolic.locallyConstant_height`), left
  multiplication by \(n\) is continuous, and the action is locally constant
  (`Inclusion.locallyConstant_action`).
- `translatedMass_eq` writes the mass of a label as the Haar measure of its
  fibre divided by the volume of \(K\).

`translatedMean J U i d n ψ` is the finite sum
\(\sum_{H,\sigma} \mathrm{translatedMass}(H,\sigma)\,\psi(H,\sigma)\), and
`translatedMean_one` shows it is `mean` for \(n = 1\).
`integral_translatedMean` shows that for any function \(f\) with
\(f(x) = \psi(H_Q(n x), \rho(x))\) on \(K\),

\[
 \frac{1}{\operatorname{vol}(K)} \int_K f(x)\,dx = \mathrm{translatedMean}(\psi).
\]

The proof applies `integral_labels` to the locally constant label above.
`translatedMean_eq` shows that two translated means agree when the two
translated joint laws agree, for parabolics in two fields \(F\) and
\(F'\) with the same transport and the same enclosing grade.

## The translated test of §5.3(6)

`translatedKernelTest J' U i π u ψ n hs H σ z` is `kernelTest` with its mean
replaced by the translated mean at \(n\):

\[
 \sum_{H',\tau} p_n(H',\tau)\,
 \psi(\pi H', \sigma^{-1}\tau)(\operatorname{pull}(\sigma^{-1}, z))\,
 u(H' - H),
\]

where \(p_n\) is the translated joint law of the smaller parabolic `J'`.
`translatedKernelTest_one` shows it is `kernelTest` for \(n = 1\).
`translatedKernelTest_eq` shows that the tests in two fields agree when the
translated joint laws agree.

`integral_translatedKernelTest` is the translated form of
`integral_kernelTest`. Let `j` be an inclusion of a Levi compact \(K_1\) into
\(K\), with compatible coordinates for the composite inclusion. Let
\(y \in K_1\) whose image lifts to the Levi of `J` with zero valuation
height. Assume the nested projection \(H_Q(x) = \pi(H_{Q'}(n x))\) for all
\(x\). Then for \(X\) in the Lie algebra of the Levi, the inflation at \(X\)
of the translated test with parameters \(H_{Q'}(n y)\) and \(\rho(y)\) equals

\[
 \frac{1}{\operatorname{vol}(K)} \int_K
 \operatorname{infl}\bigl(\psi(H_Q(x), \rho(x))\bigr)(\operatorname{Ad}(y^{-1}) X)\,
 u\bigl(H_{Q'}(n y x) - H_{Q'}(n y)\bigr)\,dx.
\]

Any function with these values on \(K\) may be integrated.

The proof is that of `integral_kernelTest`. The private lemma
`shift_integral` replaces \(x\) by \(y^{-1} x\) on \(K\), by left invariance
of Haar measure. `heightVector_mul_zero` and the hypothesis on \(y\) give
\(H_Q(y^{-1} x) = \pi(H_{Q'}(n x))\). `trans_action` composes the two
inclusions, and `inflate_action` moves the inverse action of \(y\) onto the
test. On the lattice `integral_translatedMean` gives the sum at the
reduction of \(X\). Off the lattice both sides vanish.
