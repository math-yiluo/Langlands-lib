# The Kottwitz level of an unramified unitary similitude datum in the field case

Let \(F\) be a nonarchimedean local field of characteristic zero, \(\breve{\mathcal O}\) the
completed maximal unramified integers `Integers F`, \(\breve F\) its fraction field and
\(\varphi\) the arithmetic Frobenius. Let \(D\) be an `UnramifiedSimilitudeDatum F n` with
cyclic unramified étale algebra \(L\) of degree \(d\) (`D.degree`), generator action \(\theta\)
(`D.action`) on the extended similitude group \(G_L\) (`D.upper.G`), and base similitude group
\(G_F\) (`D.base.G`) embedded by `D.baseChange`. Let \(P\) be a `FieldCompletedCoordinates D`
(module `Langlands.BaseChange.Unitary.SimilitudeFieldCompletedCoordinates`), with
\((k+1)f=d\), cycling exponent \(j\) prime to \(d\), and completed coordinates
`P.groupMap : D.upper.G →* (Fin (P.k + 1) → CompletedSimilitudeAmbient F n)` (module
`Langlands.BaseChange.Unitary.SimilitudeFieldCompletedGroup`), which turns \(\theta^j\) into the
shifted Frobenius \(\sigma_A\) (`cyclicShiftAut σ₀ P.k`, with \(\sigma_0\) =
`antidiagonalSimilitudeFrobenius F n`) and whose image is the set of points fixed by
\(\sigma_A^d\).

R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio Math. 60 (1986),
§1, printed pp. 240–244 (`kottwitz-1986-base-change-unit-elements`), sets up base change for unit
elements from an ambient group \(A\) over \(\breve F\) with a Frobenius \(\sigma\), a level
\(K_L\) and a degree \(l\): \(G=A^{\sigma}\), \(G_E=A^{\sigma^l}\), and \(\sigma\) acts on \(G_E\)
as the generator of \(\operatorname{Gal}(E/F)\). The Library packages these data as
`KottwitzLevel` (\(\sigma\), \(l\), \(K_L\), stability of \(K_L\) under \(\sigma\), and Lang's
theorem on \(K_L\) for \(\sigma\) and for \(\sigma^l\)) and the passage from \(\sigma\) to a power
\(\sigma^{j'}\) as `KottwitzTwist`. This file builds that level for \(D\) when its base
coefficient algebra is a field, and identifies its two fixed groups with \(G_F\) and \(G_L\).

## Statements

Generic group theory:

- `KottwitzLevel.ofIntegralGroupPow σ σI i h l hl hlang hlangl`: a Kottwitz level of degree
  \(l\) on a group \(A\) with automorphism \(\sigma\), from a homomorphism \(i:I\to A\)
  intertwining an automorphism \(\sigma_I\) of \(I\) with \(\sigma\), and Lang's theorem for
  \(\sigma_I\) and \(\sigma_I^l\); its level is the image of \(i\). (The Library's
  `KottwitzLevel.ofIntegralGroup` in `Langlands.BaseChange.Unitary.FrobeniusCompletionTwist` builds
  the same level in degree two.)
- `langSurjective_piCongrRight τ h`: Lang's theorem for \(\tau\) gives it for \(\tau\) acting in
  every coordinate of a product.
- `mulAut_zpow_apply_eq_self h m`, `mulAut_pow_apply_eq_self h m`: a fixed point of \(\tau\) is
  fixed by every integer (natural) power of \(\tau\).
- `zpow_apply_of_intertwining f τ ρ h m x`: if \(f\circ\tau=\rho\circ f\) then
  \(f(\tau^m x)=\rho^m(f x)\) for every integer \(m\).

The antidiagonal form:

- `antidiagonalMatrix_transpose`: the antidiagonal permutation matrix \(J\) is symmetric.
- `antidiagonalIntegralFrobenius F n`: the Frobenius
  `integralSimilitudeFrobenius F n J` of the unitary similitude group of \(J\) on the integral
  points \(\mathrm{GL}_n(\breve{\mathcal O})\times\breve{\mathcal O}^\times\)
  (`IntegralSimilitudeAmbient F n`).
- `antidiagonalUnit_hermitian`: \(\varphi(J)^{\mathsf T}=J\).
- `langSurjective_antidiagonalIntegralFrobenius_pow F n m hm`: Lang's theorem for every positive
  power of this integral Frobenius (from `langSurjective_integralSimilitudeFrobenius_pow`).

The cyclic product:

- `cyclicSimilitudeIntegralMap F n k`: the integral points of the product of \(k+1\) copies,
  mapped coordinatewise into completed points by `similitudeIntegralMap`.
- `cyclicShiftAut_cyclicSimilitudeIntegralMap`: this map intertwines the shifted integral
  Frobenius with the shifted Frobenius \(\sigma_A\).
- `langSurjective_cyclicAntidiagonalIntegralFrobenius F n k`: Lang's theorem on the integral
  points for the shifted integral Frobenius.
- `langSurjective_cyclicAntidiagonalIntegralFrobenius_pow F n k f hf`: Lang's theorem on the
  integral points for its \((k+1)f\)-th power, for \(f>0\).

In the namespace `UnramifiedSimilitudeDatum.FieldCompletedCoordinates`, for \(P\) as above:

- `P.f_pos`: \(f>0\).
- `P.level`: the Kottwitz level on
  \(A=\bigl(\mathrm{GL}_n(\breve F)\times\breve F^\times\bigr)^{k+1}\) with \(\sigma=\sigma_A\),
  degree \(l=d\), and \(K_L\) the integral points
  \(\bigl(\mathrm{GL}_n(\breve{\mathcal O})\times\breve{\mathcal O}^\times\bigr)^{k+1}\);
  `level_σ`, `level_l`, `level_KL` record these by definition.
- `P.twist`: the twist with exponent \(j'\) = `Nat.gcdA P.j D.degree`, a Bezout coefficient, so
  that \(jj'\equiv1\pmod d\); `twist_j` records it.
- `action_zpow_twist_j`: \(\theta^{jj'}=\theta\), since \(\theta^d=1\).
- `groupMap_zpow m g`: \(\Psi(\theta^{jm}g)=\sigma_A^m\,\Psi(g)\) for every integer \(m\), where
  \(\Psi\) = `P.groupMap`.
- `groupMap_action g`: \(\Psi(\theta g)=\sigma_A^{j'}\,\Psi(g)\): on \(G_E\) the generator acts as
  the twisting power of \(\sigma\).
- `mem_GE_iff x`: \(x\in G_E\) (the \(\sigma_A^d\)-fixed points) iff \(x\) is in the image of
  \(\Psi\).
- `mem_G_iff x`: \(x\in G\) (the \(\sigma_A\)-fixed points) iff \(x\) is in the image of
  \(\Psi\circ\) `D.baseChange`.

`[NeZero n]` is assumed where \(\Psi\) is used.

## Proofs

`ofIntegralGroupPow` takes the Library lemmas `mem_range_iff_of_intertwining`,
`langSurjective_restrict_range` and `langSurjective_of_intertwining` (with
`pow_apply_of_intertwining`) for the stability of the image and for Lang's theorem on it.
`zpow_apply_of_intertwining` splits a negative exponent \(-(m+1)\) and cancels
\(\rho^{m+1}\). Lang's theorem for the shifted integral Frobenius is
`langSurjective_cyclicShiftAut` applied to Lang's theorem for the first power; for the power
\((k+1)f\), `cyclicShiftAut_pow_mul` rewrites it as the \(f\)-th power acting in every
coordinate, and `langSurjective_piCongrRight` applies. The intertwining
`cyclicShiftAut_cyclicSimilitudeIntegralMap` is checked coordinatewise: the wrapped coordinate
is `completedSimilitudeFrobenius_integralMap`, the others hold by definition.

For the twist, `Nat.gcd_eq_gcd_ab` with \(\gcd(j,d)=1\) gives
\(jj'=1+d\cdot(-b)\), whence \(\theta^{jj'}=\theta\cdot(\theta^d)^{-b}=\theta\) by
`D.action_period`. Then `groupMap_zpow` follows from `groupMap_action_pow` by
`zpow_apply_of_intertwining`, and `groupMap_action` is its case \(m=j'\).

`mem_GE_iff` is `mem_range_groupMap_iff`. For `mem_G_iff`, a \(\sigma_A\)-fixed \(x\) is
\(\sigma_A^d\)-fixed, hence \(x=\Psi(g)\); injectivity of \(\Psi\) turns
\(\sigma_A\Psi(g)=\Psi(g)\) into \(\theta^j g=g\), so \(\theta g=\theta^{jj'}g=g\), and
`D.action_fixed` gives \(g\) in the image of `D.baseChange`. Conversely
\(\theta\) fixes base-changed elements (`D.action_baseChange`), so \(\theta^j\) does, and
\(\sigma_A\Psi=\Psi\theta^j\).
