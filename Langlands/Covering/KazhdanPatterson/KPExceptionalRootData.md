# Root data of exceptional Kazhdan–Patterson characters

This module collects the elementary facts about the root power characters
of an exceptional genuine torus character that the intertwining operators
at such a character need: regularity, convergence of the standard
intertwining integrals, and the vanishing pattern of the reciprocal Tate
factors entering the regularizing and normalizing products.

## Powers of the absolute value

Write \(|\cdot|\) for `kpAbsoluteValueCharacter F`, the residue-normalized
absolute value viewed as a character \(F^\times\to\mathbb C^\times\), and
\(q\) for the residue cardinality.

The module imports `KPSimpleLaurent`, which provides
`ord_eq_one_of_isUniformizingElement` (a uniformizing element of the canonical
valuation has order one); the modules built on this one use it.

- `kpAbsoluteValueCharacter_zpow_apply_unit`: every power \(|\cdot|^k\),
  \(k\in\mathbb Z\), is trivial on the integral units.
- `kpAbsoluteValueCharacter_zpow_apply_of_ord_one`,
  `norm_kpAbsoluteValueCharacter_zpow_apply_of_ord_one`: at an element of
  order one, \(|\cdot|^k\) takes the real value \(q^{-k}\).
- `kpAbsoluteValueCharacter_zpow_injective`: \(k\mapsto|\cdot|^k\) is
  injective, by evaluating at the uniformizer and using \(q>1\).
- `kpInverseTateFactor_kpAbsoluteValueCharacter_zpow`: the reciprocal Tate
  factor `kpInverseTateFactor π` of \(|\cdot|^k\) is
  \(1-|\pi|^k\), since \(|\cdot|^k\) is unramified.
- `kpInverseTateFactor_one`: the reciprocal Tate factor of the trivial
  character is \(0\).
- `kpInverseTateFactor_kpAbsoluteValueCharacter_zpow_ne_zero`: at an
  element \(\pi\) of order one and for \(k\ne0\), the factor
  \(1-q^{-k}\) is nonzero.

## Root characters given by integral exponents

Fix the data of the Kazhdan–Patterson setting: a central cocycle on
\(\mathrm{GL}_r(F)\) whose diagonal restriction is the parameter-\(c\)
torus pairing of a bimultiplicative symbol \(H\), with coefficients killed
by \(n\), and a character \(\omega\) of the center of the covered torus.
Suppose an exponent function \(e:\{0,\dots,r-1\}\to\mathbb Z\) satisfies
\[
  \chi_{ij}=|\cdot|^{e(j)-e(i)}
\]
for all positions \(i,j\), where \(\chi_{ij}\) is
`kpRootPowerCharacter σ H c n hA hσ ω i j`.

- `isKPRegular_of_rootPowerCharacter_eq_zpow`: if \(e\) is injective, then
  \(\omega\) is regular (`IsKPRegular`). If the Weyl twist of \(\omega\) by a
  lift of \(w\) equals \(\omega\), then `kpRootPowerCharacter_weylTwist` and
  injectivity of \(k\mapsto|\cdot|^k\) give
  \(e(w^{-1}j)-e(w^{-1}i)=e(j)-e(i)\) for all \(i,j\). Summing over \(j\)
  shows that \(e\circ w^{-1}=e\), so \(w=1\) by injectivity of \(e\).
- `kpIntertwiningRegularizingFactor_ne_zero_of_rootPowerCharacter_eq_zpow`:
  if \(e\) is injective, the regularizing product
  `kpIntertwiningRegularizingFactor π w`, the product over the inversions
  \((i,j)\) of \(w\) of the reciprocal Tate factors of \(\chi_{ij}\), is
  nonzero at an element of order one, since each factor is
  \(1-q^{e(i)-e(j)}\) with \(e(i)\ne e(j)\).
- `kpIntertwiningNormalizingDenominator_eq_prod_of_rootPowerCharacter_eq_zpow`:
  the normalizing denominator `kpIntertwiningNormalizingDenominator π w`,
  the product over the inversions of the reciprocal Tate factors of
  \(|\cdot|\,\chi_{ij}\), is the product of the reciprocal Tate factors of
  \(|\cdot|^{e(j)-e(i)+1}\).
- `kpIntertwiningNormalizingDenominator_eq_zero_of_rootPowerCharacter_eq_zpow`:
  it vanishes as soon as one inversion \((i,j)\) has \(e(j)-e(i)=-1\).
- `kpIntertwiningNormalizingDenominator_ne_zero_of_rootPowerCharacter_eq_zpow`:
  it is nonzero at an element of order one when no inversion has
  \(e(j)-e(i)=-1\).

## Exceptional characters

For an exceptional character (`IsKPExceptionalCharacter`),
`kpRootPowerCharacter_exceptional` gives \(\chi_{ij}=|\cdot|^{j-i}\), that
is, the exponent function \(e(i)=i\). For the Weyl twist of \(\omega\) by a
lift of the permutation matrix of \(v\),
`kpRootPowerCharacter_kpWeylTwist_of_isKPExceptionalCharacter` combines
this with `kpRootPowerCharacter_weylTwist` to give the exponent function
\(e(i)=v^{-1}(i)\). Both are injective, so the results above give:

- `isKPRegular_of_isKPExceptionalCharacter` and
  `isKPRegular_kpWeylTwist_of_isKPExceptionalCharacter`: an exceptional
  character and all its Weyl twists are regular.
- `norm_kpRootPowerCharacter_lt_one_of_isKPExceptionalCharacter`: for
  \(i<j\), \(|\chi_{ij}(\pi)|=q^{i-j}<1\) at an element of order one, so
  the convergence hypothesis of the standard intertwining integral holds
  for every permutation.
- `kpIntertwiningRegularizingFactor_ne_zero_of_isKPExceptionalCharacter`
  and `kpIntertwiningRegularizingFactor_kpWeylTwist_ne_zero_of_isKPExceptionalCharacter`:
  every regularizing product is nonzero, at the character and at each of
  its Weyl twists.
- `kpIntertwiningNormalizingDenominator_ne_zero_of_isKPExceptionalCharacter`:
  every normalizing denominator is nonzero at the character itself, since
  every inversion \((i,j)\) has \(j-i\ge1\).

## Source

Kazhdan–Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
§I.2: exceptional characters and their regularity, p. 71 (PDF p. 38);
the normalizing factors of the intertwining operators in Theorem I.2.6,
and the use of these root data in the proof of Theorem I.2.9, pp. 71–73
(PDF pp. 38–40). The computations with integral powers of the absolute
value are elementary and are derived here from the root power formula
`kpRootPowerCharacter_exceptional`.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
