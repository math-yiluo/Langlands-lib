# Restricted Gauss sums with modulus \(\pi^kc_0\)

A helper module for the proof of Kazhdan–Patterson, Proposition II.3.2 [1]
(`kpRankTwoGaussPrimeReduction`). It assembles the local computations of
`KPRankTwoGaussPrimeLocalSums` into identities for the whole restricted Gauss sum
\(g(\varepsilon,X,\pi^kc_0)\). In the (unnumbered) proof on pp. 132–133 of [1] this is the
twisted multiplicativity combined with the reciprocity law at the bottom of p. 132, and the
evaluation of the local factor \(g(\varepsilon_1,\pi^\ell X_0,\pi^k)\) on p. 133. Everything is in the namespace
`Langlands.KazhdanPatterson.KPRankTwoGaussPrime`.

## Products of local sums

The moduli here are arbitrary \(c\in K^\times\), not only \(S\)-integers.

- `gaussLocalK hζ S ε ψ X c w` is \(1\) for \(w\in S\). Otherwise it is the unit sum
  `unitSum S w hw k (localTermFun hζ ε ψ X c w)` at the level
  \(k=\)`(principalDivisor c w).toNat`, the nonnegative part \(\max(\operatorname{ord}_w c,0)\)
  of the order of \(c\) at \(w\). For \(\operatorname{ord}_w c\le0\) the level is \(0\).
- `gaussProd hζ S ε ψ X c` is the product of `gaussLocalK` over `divisorPlaces S c`.
- `kpRestrictedGaussSum_eq_gaussProd`: in the setting of `KPRankTwoGaussSumFactorization` (tame
  places outside \(S\), the conditions `IsKPRankTwoGaussAdditiveCharacter ψ S`, a representative
  set), `kpRestrictedGaussSum hζ ε ψ S X c hc T` equals `gaussProd hζ S ε ψ X (unitOf c hc)`.
- `gaussLocalK_insert` (assuming `IsKPRankTwoGaussAdditiveCharacter ψ S`): at a tame place \(w\notin S\cup\{v\}\) with \(w(X)\le1\) and \(w(c)<1\), the
  local factor is the same for \(S\) and for \(S\cup\{v\}\) (`unitSum_eq_of_subset`).
- Valuation helpers: `valuation_eq_exp_principalDivisor_unit`, `valuation_eq_exp_toNat`,
  `one_le_toNat_of_lt_one`, `toNat_principalDivisor_eq`. `isKPRankTwoGaussAdditiveCharacter_mono`
  shows that the conditions on \(\psi\) pass from \(S\) to any larger set.
  `ε_localPairing_pow_of_dvd` gives \(\varepsilon((a,b)_w)^k=1\) for \(n\mid k\).

## The prime \(\pi\)

Assume \(v\notin S\), every place outside \(S\) is tame, and \(\pi\in K^\times\) has principal
divisor \(v\) outside \(S\): `principalDivisor π w = if w = v then 1 else 0` for \(w\notin S\). So
\(v(\pi)=\exp(-1)\) (`valuation_prime_self`) and \(w(\pi)=1\) at the other places outside \(S\)
(`valuation_prime_of_ne`, `valuation_pow_mul_of_ne`). Let \(X\in K\) be integral outside \(S\) with
\(v(X)=\exp(-\ell)\), and let \(c_0\in K^\times\) have \(v(c_0)=1\). Except for the valuation
lemmas, `mem_divisorPlaces_pow_mul`, `prod_divisorPlaces_pow_mul` and `localPairing_reciprocity`,
the results below also assume `IsKPRankTwoGaussAdditiveCharacter ψ S`: \(\psi_w\) has conductor
\(\mathcal O_w\) at every finite place \(w\notin S\) (p. 129 of [1]). This supplies the trivial phase on
integral inputs and the local constancy needed for the substitutions in
`KPRankTwoGaussPrimeLocalSums`; without it the evaluations below can fail.

- `mem_divisorPlaces_pow_mul`, `prod_divisorPlaces_pow_mul`: the divisor places of \(\pi^kc_0\)
  outside \(S\) are \(v\) (when \(k\ge1\)) together with the divisor places of \(c_0\) outside
  \(S\cup\{v\}\).
- `gaussLocalK_pow_mul_of_mem`: at a divisor place \(w\) of \(c_0\) outside \(S\cup\{v\}\),
  the factor for \(\pi^kc_0\) is \(\varepsilon((c_0,\pi)_w)^k\) times the factor for \(c_0\) at
  \(S\cup\{v\}\) (`unitSum_cofactor`, `gaussLocalK_insert`). `gaussLocalK_shift` moves a power
  \(\pi^m\), \(m\in\mathbf Z\), into the numerator (`unitSum_cofactor_shift`).
- `gaussProd_pow_mul_of_dvd`: for \(k\le\ell\) with \(n\mid k\),
  \[g(\pi^kc_0)=\Phi_k\,g_{S\cup\{v\}}(X,c_0),\qquad \Phi_0=1,\ \Phi_k=q^k-q^{k-1}\ (k\ge1).\]
  The factor at \(v\) is `unitSum_prime_of_dvd`. The twists \(\varepsilon((c_0,\pi)_w)^k\) are
  \(1\) because \(n\mid k\).
- `gaussProd_pow_mul_eq_zero`: if \(\pi\in R\), \(\varepsilon\) is injective and \(k\ge1\), then
  \(g(\pi^kc_0)=0\) when \(k\le\ell\) with \(n\nmid k\), or when \(k\ge\ell+2\). In the first case the
  witness \(a\) of `exists_localPairing_pow_eq_one_imp_dvd` satisfies
  \(\varepsilon((\pi,a)_v^k)\ne1\), and `unitSum_prime_eq_zero_of_witness` applies. In the second
  case `unitSum_prime_eq_zero_of_large` applies.
- `localPairing_reciprocity`: if \(c_0\) lies in `kpGaussLocallyNthPowers S n` and is integral
  outside \(S\cup\{v\}\), then
  \((c_0,\pi)_v\prod_{w}(c_0,\pi)_w=1\), the product over the divisor places of \(c_0\) outside
  \(S\cup\{v\}\). This is the product formula `WeilHilbertSymbol.kpNumberFieldPlacePairing_product`.
  The factors at the places of \(S\) and at infinity are \(1\) because \(c_0\) is an \(n\)-th power
  there (`mapPlaceUnit_isNthPower`). The factors at the remaining places are \(1\) because both
  entries are units there.
- `gaussProd_pow_mul_critical`: under the same hypotheses on \(c_0\), for \(k=\ell+1\),
  \[g(X,\pi^{\ell+1}c_0)=q^\ell\;G\;g_{S\cup\{v\}}\bigl(X\pi^{\,n-2(\ell+1)},c_0\bigr),\]
  where \(G\) = `gaussLocalK hζ S (ε ^ (ℓ + 1)) ψ (X / π ^ ℓ) π v` is the local Gauss sum modulo
  \(\pi\) with character \(\varepsilon^{\ell+1}\) and numerator \(X/\pi^\ell\). Put
  \(\eta_w=\varepsilon((c_0,\pi)_w)\). At a divisor place \(w\) of \(c_0\), shifting the numerator
  by \(\pi^m\) with \(m=n-2(\ell+1)\) turns the twist \(\eta_w^{\ell+1}\) into
  \(\eta_w^{\ell+1+m}=\eta_w^{-(\ell+1)}\), since \(\eta_w^n=1\). The factor at \(v\) is
  \(q^\ell\,\varepsilon((\pi,c_0)_v)^{\ell+1}G\) (`unitSum_prime_critical`). By reciprocity,
  \(\varepsilon((\pi,c_0)_v)=\prod_w\eta_w\), so the twists cancel.

## Reference

[1] D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de
l'IHÉS 59 (1984), §II.3, pp. 128–133.
