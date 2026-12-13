# Schwartz–Bruhat pullback on regular powers

`KPStarPullbackTestStatement` constructs a matching linear Schwartz–Bruhat function from a covering Schwartz–Bruhat function $\tilde f$ supported over regular semisimple elements with determinant an $n$-th power. It uses the setting of `KPStarPullbackMatchingStatement`, with $r,n>0$, a characteristic-zero nonarchimedean local field containing a primitive $n$-th root of unity, the determinant twist with the Hilbert symbol or its inverse, the diagonal torus formula, a local splitting and Borel measures. In even degree assume additionally that the corrected star map is continuous at every $x$ with $x^n$ regular semisimple.

For each choice of Haar measure on field units, one Haar measure on the covering centre works for all these functions and characters. For a faithful coefficient character $\epsilon$, `kpStarPullback` is the function

$$
f(x) = \frac{\Delta(x^n)\sum_{a\in\mu_n(F)}\tilde f(\iota(a)x^*)\epsilon(a)}{\Delta(x)}.
$$

Here $\Delta$ is `kpWeylDiscriminantFactor`, $x^*$ is `kpTwistedStarMap` and division by zero has value zero. The same $f$ matches $\tilde f$ for every linear central character with open kernel in the sense of `AreKPCentralAverageMatching`.

## Proof

* `kpRegular_of_regular_pow` diagonalizes $x^n$ over an algebraic closure. Since $x$ commutes with this diagonal matrix in the same basis, it is diagonal there too. Its entries are distinct because their powers are distinct. Separability descends to the base field.
* `kpWeylFactor_regular` uses the ordinary Weyl differential to prove nonvanishing of the discriminant at a regular element. Its valuation is locally constant there, so the Weyl factor is locally constant and nonzero.
* `continuous_kpTwistedStarMap_of_odd` removes the determinant correction since $n$ divides $n(n-1)/2$ for odd $n$. The uncorrected power lift is continuous in the local splitting topology.
* `kpStarPullback_mem` applies `kpRegularPowerCompactness` to the projected support of $\tilde f$. Outside the resulting compact set the pullback is locally zero. At each point of the set, continuity of the corrected star map and local constancy of $\tilde f$ give local constancy of every summand. Both Weyl factors are locally constant there.
* `kpStarPullbackTest` cancels the nonzero denominator on regular powers and applies `kpStarPullbackMatching`.
