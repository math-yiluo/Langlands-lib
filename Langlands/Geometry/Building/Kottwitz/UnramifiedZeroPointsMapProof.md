# Functoriality of the zero subgroups over \(K\): proof

`unramifiedZeroPointsMap` proves
`Langlands.Geometry.Building.UnramifiedZeroPointsMapStatement`
unconditionally, at arbitrary universe `u`. For a nonarchimedean local
field \(F\) with maximal unramified extension \(K=F^{\mathrm{ur}}\)
(`UnramifiedClosure F`), every homomorphism \(f:G\to H\) of group schemes
over \(K\) maps \(G(K)^0\) into \(H(K)^0\), for arbitrary supplied data
`EG : UnramifiedZeroDatum F G` and `EH : UnramifiedZeroDatum F H`.

Mathematically this is the unramified part of Kaletha–Prasad, *Bruhat–Tits
Theory: A New Approach* (2023), Proposition 11.5.4 (\(G(K)^0\) is the
kernel of the Kottwitz homomorphism) together with Lemma 11.5.1
(naturality of the Kottwitz homomorphism), printed pp. 430–431
(PDF pp. 461–462). Both are applied with the field of definition equal to
\(K\) itself.

## Auxiliary results

- `baseChangeCoeffEquiv_self`: for a field \(k\) and a group scheme \(G\)
  over \(k\), the coefficient-point equivalence `baseChangeCoeffEquiv k k G`
  of the self-pullback agrees with `rationalCoeffEquiv k G` after the
  self-pullback isomorphism `selfBaseChangeIso k G`. The proof rewrites with
  `rationalCoeffEquiv_map`, `selfBaseChangeIso_coefficient` and
  `coefficientBaseChangeEquiv_rationalCoeffEquiv`.
- `isSepClosure_unramifiedClosure`: `SeparableClosure F` is a separable
  closure of `UnramifiedClosure F`. It is separably closed, and it is
  separable over \(K\) because it is separable over \(F\)
  (`Algebra.isSeparable_tower_top_of_isSeparable`).
- `mem_zeroPoints_iff_reductiveKottwitz_eq_one`: given this separable
  closure instance, a rational point \(x\in G(K)\) lies in
  `E.zeroPoints` exactly when
  `Kottwitz.reductiveKottwitz F (UnramifiedClosure F) G` sends
  `rationalCoeffEquiv (UnramifiedClosure F) G x` to \(1\). Here the
  connected reductivity of \(G\) is the one supplied by the simply
  connected derived cover in `E`.

## Proof of the membership criterion

The published `Kottwitz.unramifiedZeroKernel` applies to a group defined
over a field \(k\) and a datum on its base change to \(K\). Take \(k=K\);
the required instances are the identity algebra structure, the inclusion
of \(K\) into `SeparableClosure F`, normality of \(K\) over itself and
the separable closure instance above. Write \(e\) for
`selfBaseChangeIso K G` from the self-pullback \(G_K\) to \(G\). Then
`E.isoTransport e.symm` is a datum on \(G_K\), and for it the kernel
theorem gives: \(y\in G_K(K)\) lies in its zero subgroup exactly when the
Kottwitz homomorphism sends `baseChangeCoeffEquiv K K G y` to \(1\).

Every \(x\in G(K)\) is the image of some \(y\) under the rational-point
equivalence `rationalPoints.mapEquiv e`. By
`UnramifiedZeroDatum.map_zeroPoints_eq_of_iso`, the image of the zero
subgroup of `E.isoTransport e.symm` under this equivalence is
`E.zeroPoints`, so \(x\in\) `E.zeroPoints` exactly when \(y\) lies in the
transported zero subgroup (`Subgroup.mem_map_iff_mem`, using injectivity).
`baseChangeCoeffEquiv_self` rewrites the coefficient point of \(y\) as
`rationalCoeffEquiv K G x`.

## Proof of the theorem

Let \(x\in\) `EG.zeroPoints`. By the membership criterion, the Kottwitz
homomorphism of \(G\) is trivial on the coefficient point of \(x\). By
`rationalCoeffEquiv_map`, the coefficient point of \(f(x)\) is the image of
that of \(x\) under the coefficient-point map of \(f\). The first part of
the published `Kottwitz.reductiveKottwitzFunctoriality`, with \(k=K\),
expresses the Kottwitz value of this image as `fundamentalInertiaMap`
applied to the Kottwitz value of \(x\). Since that value is \(1\) and
`fundamentalInertiaMap` is additive, the Kottwitz value of \(f(x)\) is
\(1\). The membership criterion for `EH` then gives
\(f(x)\in\) `EH.zeroPoints`.
