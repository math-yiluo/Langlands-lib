# Matching of the affine elliptic supercusp tests

`kpAffineMatching` proves `KPAffineMatchingStatement`. Let $F$ be a
nonarchimedean local field of characteristic zero containing a primitive
$n$-th root of unity, with $|n|_F=1$. Work in rank $m+1$ with the indicated
Hilbert pairing or its inverse, the prescribed diagonal cocycle formula and
local splitting data. Fix a Haar measure on $F^\times$. There is a Haar
measure on the covering centre for which the following pair satisfies
`AreKPCentralAverageMatching`.

* Let $t$ be the affine elliptic test from a uniformizer and nontrivial
  additive and multiplicative characters of the residue field. The linear
  test is $x\mapsto t(x^n)$.
* For any compact open subgroup $S$ projecting bijectively onto the Iwahori
  radical $I^+$, the covering test is $y\mapsto t(p(y))$ on $S$ and zero
  elsewhere, where $p$ is the projection.

The measure works simultaneously for all these choices, all faithful
coefficient characters and every linear character of $F^\times$ with open
kernel.

## Proof

This is a specialization of `kpStarPullbackMatching`. Every element of
$I^+$ has an $n$-th root there by `kpAffineTamePower`, so the determinant
condition holds on the support of the covering test. The same fact kills
the determinant correction to the star map on $I^+$. When the degree is
even, convergence of powers with exponents coprime to $n$ gives trivial
star sign there by `kpStarSign_eq_one_of_tendsto_coprime`.

For $x^n$ regular semisimple, consider the coefficient sum over the lifts
of $x^n$ in the pointwise identity. If $t(x^n)=0$, each summand vanishes.
Otherwise `kpAffinePowerTest.exists_translate` gives a scalar $n$-th root
of unity taking $x$ into $I^+$. This translation preserves the star map and
the Weyl discriminant. On the translate the star image is the $n$-th power
of a lift in $S$, and the Weyl factor is unchanged under the power by
`kpWeylDiscriminantFactor_pow_eq_of_tendsto_coprime`. Projection is
injective on $S$, so only the identity coefficient contributes. This proves
`kpAffinePullback.pointwise` and hence matching of the central averages.
