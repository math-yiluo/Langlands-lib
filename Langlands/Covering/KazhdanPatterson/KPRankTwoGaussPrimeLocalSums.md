# Local Gauss sums at a prime and at the places prime to it

A helper module for the proof of Kazhdan–Patterson, Proposition II.3.2 [1]
(`kpRankTwoGaussPrimeReduction`). It computes the local factors of the restricted Gauss sum
\(g(\varepsilon,X,c)\) for a modulus \(c=\pi^kc_0\). In the (unnumbered) proof on pp. 132–133 of
[1] this is the evaluation of the local factor \(g(\varepsilon_1,\pi^\ell X_0,\pi^k)\) on p. 133
(\(\Phi(\pi^k)\) for \(k\le\ell\) with \(n\mid k\), \(N(\pi)^\ell g(\varepsilon_1^{\ell+1},X_0,\pi)\)
for \(k=\ell+1\), and \(0\) otherwise), and the local part of
the twisted multiplicativity on p. 132. Everything is in the namespace
`Langlands.KazhdanPatterson.KPRankTwoGaussPrime`. Write \(F_{X,c}\) for
`localTermFun hζ ε ψ X c w` (module `KPRankTwoGaussPrimeLocalTerms`) and \(\Sigma_k\) for
`unitSum S w hw k` (module `KPRankTwoGaussPrimeUnitSums`).

## From the factorization to unit sums

`kpRestrictedGaussSum_eq_prod_localGaussSum` (module `KPRankTwoGaussSumFactorization`) writes
\(g(\varepsilon,X,c)\) as a product over the places of `divisorPlaces S c` of finite sums
`localGaussSum`. `gaussLocal hζ S ε ψ X c hc w` is the unit sum
\(\Sigma_{k_w}(F_{X,c})\) at the order \(k_w\) of \(c\) at \(w\) (and \(1\) for \(w\in S\)).
`sum_filter_isUnit_eq_unitSum` turns a finite sum over the unit classes into a `unitSum`,
`localGaussSum_eq_gaussLocal` identifies the two local factors, and
`kpRestrictedGaussSum_eq_prod_gaussLocal` restates the factorization with `gaussLocal`; like the
factorization it assumes `IsKPRankTwoGaussAdditiveCharacter ψ S` (see below).

## Standing hypothesis on \(\psi\)

Except for `unitSum_localTermFun_mul_modulus`, `valuation_pow_mul` and `localTermFun_prime`, every
result below assumes `IsKPRankTwoGaussAdditiveCharacter ψ S`. Besides continuity, triviality on
\(K\) and nontriviality, this says that at each finite place \(w\notin S\) and for
\(x\in K_w\), \(\psi_w(xy)=1\) for all \(y\in\mathcal O_w\) if and only if \(x\in\mathcal O_w\):
the local component \(\psi_w\) has conductor \(\mathcal O_w\), as fixed on p. 129 of [1]. It
gives the trivial phase \(\psi_w=1\) on integral inputs and the local constancy of \(F_{X,c}\)
(`localTermFun_isLocallyConstantAt`) that permits the substitutions \(d\mapsto ad\) and
\(d\mapsto d+t\). Without it the evaluations below fail; for instance the phase at \(v\) need not
be \(1\) for \(k\le\ell\).

## Places where \(\pi\) is a unit

Let \(w\notin S\) be tame and \(k\ge1\).

- `unitSum_localTermFun_mul_modulus` (no hypothesis on \(\psi\)): for \(w(b)=1\),
  \(\Sigma_k(F_{X,bc})=\Sigma_k(F_{X/b,c})\). After `localTermFun_mul_modulus` the factor
  \(\varepsilon((b,d)_w)\) is \(1\) on units by `localPairing_of_valuation_eq_one`.
- `unitSum_localTermFun_twist`: for \(w(a)=1\) and \(w(X)\exp(-k)\le w(c)\),
  \(\Sigma_k(F_{X,c})=\varepsilon((c,a)_w)\,\Sigma_k(F_{Xa,c})\). This is the substitution
  \(d\mapsto ad\) (`unitSum_comp_mul`, `localTermFun_mul_arg`).
- `unitSum_cofactor`: if \(w(\pi)=1\), \(w(c_0)=\exp(-e)\) with \(e\ge1\), and \(w(X)\le1\), then
  \(\Sigma_e(F_{X,\pi^kc_0})=\varepsilon((c_0,\pi)_w)^k\,\Sigma_e(F_{X,c_0})\).
  `unitSum_cofactor_shift` is the same for an integer power \(m\):
  \(\Sigma_e(F_{X,c_0})=\varepsilon((c_0,\pi)_w)^m\,\Sigma_e(F_{X\pi^m,c_0})\). These are the
  residue symbols of powers of \(\pi\) modulo \(c_0\) in the twisted multiplicativity on p. 132 of
  [1], moved into the numerator.

## The place \(v\) of \(\pi\)

Let \(v\notin S\) be tame, \(v(\pi)=\exp(-1)\), \(v(c_0)=1\) and \(v(X)=\exp(-\ell)\), and (except
in `valuation_pow_mul` and `localTermFun_prime`) let \(\psi\) satisfy
`IsKPRankTwoGaussAdditiveCharacter ψ S`.
`valuation_pow_mul` computes \(v(\pi^kc_0)=\exp(-k)\). By `localTermFun_prime`, on \(v\)-adic units \(d\)
the factor \(F_{X,\pi^kc_0}(d)\) is \(\varepsilon((\pi,d)_v^k)\,\psi_v(-Xd/\pi^kc_0)\). For
\(k\le\ell\) the phase is \(1\) (`phase_prime_eq_one`).

- `unitSum_prime_of_dvd`: if \(1\le k\le\ell\) and \(n\mid k\), every summand is \(1\). The sum is the
  number \(q^k-q^{k-1}\) of units (`unitSum_one`), the value \(\Phi(\mathfrak p^k)\) of [1].
- `unitSum_prime_eq_zero_of_witness`: if \(1\le k\le\ell\) and some unit \(a\) has
  \(\varepsilon((\pi,a)_v^k)\ne1\), the substitution \(d\mapsto ad\) multiplies the sum by that
  value, so the sum is \(0\).
- `unitSum_prime_eq_zero_of_large`: if \(k\ge\ell+2\) and \(\pi\in R\), the sum is \(0\). Put
  \(z=X/\pi^{\ell+1}c_0\), so \(v(z)=\exp(1)\). Since the conductor of \(\psi_v\) is
  \(\mathcal O_v\), `exists_phase_ne_one` gives \(s\in\mathcal O_K\) with
  \(\psi_v(-zs)\ne1\). The translation \(d\mapsto d+t\) by the \(S\)-integer
  \(t=\pi^{k-\ell-1}s\), with \(v(t)<1\), leaves the sum unchanged (`unitSum_comp_add`). It keeps
  the symbol and multiplies the phase by \(\psi_v(-Xt/\pi^kc_0)=\psi_v(-zs)\).
- `unitSum_prime_critical`: for \(k=\ell+1\),
  \[\Sigma_{\ell+1}(F_{X,\pi^{\ell+1}c_0})=q^\ell\,\varepsilon((\pi,c_0)_v)^{\ell+1}\,
  \Sigma_1\bigl(F^{\varepsilon^{\ell+1}}_{X/\pi^\ell,\pi}\bigr),\]
  where the last factor uses the character \(\varepsilon^{\ell+1}\). The function is locally
  constant at level \(1\), so level reduction (`unitSum_of_locallyConstant_le`) gives the factor
  \(q^\ell\). The substitution \(d\mapsto c_0d\) (`unitSum_localTermFun_twist`) followed by
  `unitSum_localTermFun_mul_modulus` removes \(c_0\) from the modulus. The cost is the factor
  \(\varepsilon((\pi^{\ell+1}c_0,c_0)_v)=\varepsilon((\pi,c_0)_v)^{\ell+1}\). Finally
  \(\varepsilon((\pi^{\ell+1},d)_v)=\varepsilon^{\ell+1}((\pi,d)_v)\) and
  \(Xd/\pi^{\ell+1}=(X/\pi^\ell)\,d/\pi\).

## Reference

[1] D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de
l'IHÉS 59 (1984), §II.3, pp. 128–133.
