# Local factors of rank-two Gauss sums as functions on the field

A helper module for the proof of Kazhdan–Patterson, Proposition II.3.2 [1]
(`kpRankTwoGaussPrimeReduction`). The local term `localTerm` of
`KPRankTwoGaussSumFactorization` is a function of an \(S\)-integer \(d\) and an \(S\)-integral
modulus \(c\). This module rewrites it as a function `localTermFun` of \(d\in K\) and
\(c\in K^\times\), so that the modulus can be split as \(c=\pi^kc_0\) with factors that are not
\(S\)-integral. Everything is in the namespace `Langlands.KazhdanPatterson.KPRankTwoGaussPrime`.

## The pairing

`localPairing hζ v a b` is the Kazhdan–Patterson pairing
`WeilHilbertSymbol.kpNumberFieldPlacePairing hζ` at the finite place \(v\), applied to the images
of \(a,b\in K^\times\) in the completion. Proved properties:

- bimultiplicativity (`localPairing_mul_left`, `localPairing_mul_right`, the power versions
  `localPairing_pow_left`, `localPairing_pow_right`, `localPairing_zpow_right`), the swap rule
  `localPairing_swap` \((b,a)_v=(a,b)_v^{-1}\), and \((a,b)_v^n=1\) (`localPairing_pow_n`);
- at a tame place \(v\): \((a,b)_v=1\) when \(a\) and \(b\) are \(v\)-adic units
  (`localPairing_of_valuation_eq_one`) and when \(v(b-1)<1\)
  (`localPairing_principalUnit_right`). Hence \((a,d)_v=(a,e)_v\) whenever \(e\) is a \(v\)-adic
  unit and \(v(d-e)<1\) (`localPairing_eq_of_sub_lt`);
- `mapPlaceUnit_isNthPower`: an element of `kpGaussLocallyNthPowers S n` is an \(n\)-th power in
  the completion at every place of \(S\) and at every infinite place.

## The additive phase

`phase ψ v x` is \(\psi_v(-x)\), the value of \(\psi\) on the adele that is \(-x\) at \(v\) and \(0\)
elsewhere. It turns sums into products, `phase ψ v (x + y) = phase ψ v x * phase ψ v y`
(`phase_add`); in this sense it is an additive character of \(K\). If \(\psi\) satisfies
`IsKPRankTwoGaussAdditiveCharacter ψ S` and \(v\notin S\), the conductor of \(\psi_v\) is
\(\mathcal O_v\). So the phase is \(1\) at \(v\)-integral \(x\) (`phase_eq_one`) and depends only on
\(x\) modulo \(\mathcal O_v\) (`phase_eq_of_sub`).

## The local factor

`localTermFun hζ ε ψ X c v d` is \(\varepsilon((c,d)_v)\,\psi_v(-Xd/c)\) for \(d\ne0\), and
\(\psi_v(0)=1\) for \(d=0\). `localTerm_eq_localTermFun` shows that it agrees with `localTerm` on
\(S\)-integers. Proved rules (for \(d\ne0\)):

- `localTermFun_mul_arg`: \(F_{X,c}(ad)=\varepsilon((c,a)_v)\,F_{Xa,c}(d)\);
- `localTermFun_mul_modulus`: \(F_{X,bc}(d)=\varepsilon((b,d)_v)\,F_{X/b,c}(d)\);
- `localTermFun_isLocallyConstantAt`: assume `IsKPRankTwoGaussAdditiveCharacter ψ S`, so that
  \(\psi_v\) has conductor \(\mathcal O_v\) at every finite place \(v\notin S\). At a tame place
  \(v\notin S\), if \(v(X)\exp(-j)\le v(c)\) with \(j\ge1\), then \(F_{X,c}\) is locally constant at
  level \(j\) on the \(v\)-adic units in the sense of `IsLocallyConstantAt` (module
  `KPRankTwoGaussPrimeUnitSums`). The conductor condition makes the phase
  \(\psi_v(-Xd/c)\) depend only on the class of \(d\) modulo \(\mathfrak p_v^j\); for a character of
  smaller conductor the conclusion can fail.

## Reference

[1] D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de
l'IHÉS 59 (1984), §II.3, pp. 128–133.
