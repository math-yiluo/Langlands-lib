# The absolute exponent of the quasicharacter of the rank-two Gauss sum series

This module proves `existsUnique_hasAbsoluteExponent`. Let \(R=\mathcal O_{K,S}\) be a
principal ideal domain and \(n\neq 0\). Let \(\varphi\) be a `KPGaussSeriesCharacter K S n`: a
continuous character of `KPGaussLocalPowerGroup K S n` that is trivial on the diagonal image of
`kpGaussModulusUnits S n`, the group \(U_n(\mathfrak A)\) of p. 131 of Kazhdan–Patterson [1]. The
triviality on \(U_n(\mathfrak A)\) is essential: without it the two sides of the formula below
can be incompatible at a diagonal \(S\)-unit. Then \(\varphi\) has exactly one real \(\sigma\) with
`KPGaussSeriesCharacter.HasAbsoluteExponent φ σ`, which is the exponent \(\sigma(\varphi)\) of p. 132 of
[1]:

\[
|\varphi((x_v)_v)|=\Bigl(\prod_{v\in S\cup S_\infty}|x_v|_v\Bigr)^{-\sigma}.
\]

The source derives existence from the \(S\)-unit theorem. The proof here passes through the
Hecke extension `heckeExtension φ` of the module `KPRankTwoGaussHeckeExtension` instead.
Everything is in the namespace `Langlands.KazhdanPatterson.KPRankTwoGaussHecke`.

## Absolute values of Hecke characters

`exists_norm_eq_ideleClass_rpow` shows that for every Hecke character \(\omega\) there is a real
\(a\) with \(|\omega(x)|=\|x\|^{a}\) for all idele classes \(x\), where \(\|\cdot\|\) is the idele
class norm `IdeleAbsoluteValue.ideleClass`. Fix an infinite place \(w\). By
`HeckeEulerProduct.exists_norm_infiniteComponent_ray`, \(|\omega|\) is \(t\mapsto e^{bt}\) along the
positive real ray at \(w\). Each idele class \(x\) has the same norm as a point \(y\) of this ray,
and \(|\omega(x/y)|=1\) by `HeckeEulerProduct.norm_eq_one_of_ideleClass_eq_one`. Comparing the
two exponentials gives \(a=b/m_w\), where \(m_w\) is the multiplicity of \(w\).
`norm_finiteComponent_eq_rpow` and `norm_infiniteComponent_eq_rpow` restate this for the local
components: \(|\omega_v(b)|=|b|_v^{a}\) at a finite place and \(|\omega_w(b)|=(|b|^{m_w})^{a}\) at an
infinite place.

## Existence

Let \(\omega\) be a Hecke extension of \(\varphi\) with \(|\omega|=\|\cdot\|^{t}\).
`hasAbsoluteExponent_of_isHeckeExtension` shows that \(\varphi\) has absolute exponent \(-t/n\).
Write an element of the local power group as \((b_v^n)_{v}\) with \(b_v\in K_v^\times\) for \(v\in S\)
and \(v\mid\infty\). The second clause of `IsHeckeExtension` gives
\(\varphi((b_v^n)_v)=\prod_v\omega_v(b_v)\). By the formulas above its absolute value is
\(\bigl(\prod_v|b_v|_v\bigr)^{t}=\bigl(\prod_v|b_v^n|_v\bigr)^{t/n}\) (`pow_rpow_div`). Applying
this to `heckeExtension φ` gives existence.

## Uniqueness

`hasAbsoluteExponent_unique` evaluates two exponents \(\sigma_1,\sigma_2\) at the element that is
\(r(1)^n\) at one infinite place \(w\) and trivial elsewhere. Here \(r\) is the positive real ray at
\(w\) (`HeckeEulerProduct.exists_norm_ringHom`). By `kpGaussLocalAbsoluteValue_mulSingle`, its
normalized absolute value is \((e^{n})^{m_w}>1\). Comparing logarithms of the two expressions
for \(|\varphi|\) forces \(\sigma_1=\sigma_2\).

## Reference

[1] D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de
l'IHÉS 59 (1984), §II.3, pp. 131–132.
