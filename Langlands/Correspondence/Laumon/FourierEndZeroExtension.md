# Restriction of the shifted zero extension to the source traits

Let \(k\) be a finite field, \(\ell\) a prime different from the characteristic of \(k\), and
\(\Lambda\) the condensed coefficient ring of \(\overline{\mathbf Q}_\ell\)
(`Profinite.padicAlgClRingObj ℓ`). Let \(j:\mathbf G_m\hookrightarrow\mathbf A^1_k\) be the
open immersion (`gmOpen k`), \(F\) a lisse sheaf on \(\mathbf G_m\), and
\(K=j_!F[1]\) (`zeroExtendedShift k ℓ F`). Laumon's chart comparison (1987), (2.4.2.1),
printed p. 162, and its use in (2.5.4), printed p. 167, restrict \(K\) to the henselian
traits of the source line at \(0\) and at \(\infty\). This module computes these two
restrictions in the ambient derived categories of \(\Lambda\)-modules.

- `zeroExtendedShift_originTraitIso F`: the derived pullback of \(K\) along the origin trait
  `endTraitToChart k .zero` is isomorphic to \((j_{0!}F_0)[1]\). Here
  \(j_0\) is the inclusion `puncturedEndToTrait k .zero` of the punctured trait, \(F_0\) is
  `localFourierInput ℓ` of the pullback `F.upperStar ℓ (puncturedEndToGm k .zero)` of \(F\) to
  the punctured trait, and \(j_{0!}\) is the derived extension by zero.
- `zeroExtendedShift_puncturedInfinityIso F`: the derived pullback of \(K\) along the
  punctured trait at infinity `puncturedEndToLine k .infinity` is isomorphic to
  \(F_\infty[1]\), where \(F_\infty\) is `localFourierInput ℓ` of the pullback
  `F.upperStar ℓ (puncturedEndToGm k .infinity)`.

## The Cartesian square at the origin

`isPullback_puncturedEndToGm_zero` shows that the square formed by the punctured trait
\(\eta_0\to\mathbf G_m\), the inclusion \(\eta_0\to S_0\), the inclusion
\(\mathbf G_m\to\mathbf A^1\) and the trait \(S_0\to\mathbf A^1\) is Cartesian. The chart sends
the coordinate to the uniformizer of the end ring, so the inverse image of \(\mathbf G_m\) in
\(S_0\) is the basic open of the uniformizer (`endTraitToChart_preimage_gmOpen`). That basic
open is the range of the punctured trait, by `PrimeSpectrum.localization_away_comap_range`.
`IsOpenImmersion.isPullback` then gives the square.

## Base change for extension by zero

The traits are not of finite type over \(k\). The six-functor library's base change for
extension by zero on bounded constructible complexes
(`isIso_boundedConstructibleOpenImmersionLowerShriekBaseChange'`) therefore does not apply,
and the module proves the ambient version with private lemmas. Take a Cartesian square of
schemes
\[
\begin{array}{ccc}
X' & \xrightarrow{g'} & X\\
{\scriptstyle j'}\downarrow & & \downarrow{\scriptstyle j}\\
Z' & \xrightarrow{g} & Z
\end{array}
\]
with \(j\) and \(j'\) open immersions and \(j'\) quasi-compact. Composites below are written
with the usual \(\circ\), applying the right-hand functor first; the Lean docstrings write the
same composites in diagrammatic order with `⋙`. The exchange morphism
\(j'_!\circ L(g')^*\to Lg^*\circ j_!\) of functors from complexes on \(X\) to complexes on
\(Z'\) is `Adjunction.exchangeLeft` of the adjunctions \(j_!\dashv Lj^*\) and
\(j'_!\dashv Lj'^*\) and of the pullback comparison of the square. It is an isomorphism at
every object, for the following reasons.

- After \(Lj'^*\) it is an isomorphism because the units of both adjunctions are invertible,
  that is, both extensions by zero are fully faithful (`Adjunction.isIso_map_exchangeLeft_app`).
- After pullback to the reduced closed complement of \(X'\), source and target both vanish.
  Since the square is Cartesian, the range of \(j'\) is the preimage under \(g\) of the range of
  \(j\). Hence the closed complement of \(X'\) maps into the complement of \(X\), and the
  pullback of an extension by zero to a scheme that misses the open is zero
  (`isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint`).
- The pullbacks to \(X'\) and to its closed complement jointly reflect isomorphisms
  (`jointlyReflectIsomorphisms_leftDerivedUpperStar_of_isCompl`).

Its inverse is the natural isomorphism \(Lg^*\circ j_!\cong j'_!\circ L(g')^*\).

## The two restrictions

At the origin, the underlying complex of \(j_!F\) is the derived extension by zero of the
lisse complex of \(F\), by the compatibility of extension by zero with the bounded
constructible subcategory. The base change isomorphism for the Cartesian square above moves
the pullback inside the extension by zero.

At infinity, the punctured trait factors through \(\mathbf G_m\)
(`puncturedEndToGm k .infinity`). Derived pullback is compatible with this composition, and
the restriction isomorphism \(j^*j_!F\cong F\) (`zeroExtendedLisseRestrictionIso`) removes
the extension by zero.

In both cases, derived pullback of a lisse sheaf placed in degree zero is the pulled-back sheaf
placed in degree zero (`leftDerivedUpperStarSingleIso`). The adic and condensed models of
pullback agree (`adicUpperStarCompCondensedModIso`), which identifies the result with the local
input. The shift by one passes through the inclusion of the bounded constructible
subcategory and through derived pullback, by their commutation with shifts.

The source is `laumon-1987-fourier-weil`, SHA256
`c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

The natural base-change isomorphism here is the inverse of the exchange morphism. The objectwise comparison for the same square is `derivedOpenExtensionPullbackIso`. [Pullback of extension by zero](DerivedOpenExtensionPullback.md)
