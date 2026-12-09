# Bounds for the rank-two restricted Gauss sum

This module bounds the restricted Gauss sum \(g(\varepsilon,X,c)\) of Kazhdan–Patterson §II.3 [1]
through its factorization into local Gauss sums (`kpRestrictedGaussSum_eq_prod_localGaussSum`
in `KPRankTwoGaussSumFactorization`). Let \(v\notin S\) be a place dividing \(c\), with order
\(k_v\) and residue field of order \(q_v\). `localBound X v k` is \(\sqrt{q_v}\) when \(k=1\) and
\(v(X)=1\), and \(q_v^{k}\) otherwise.

The main result `norm_kpRestrictedGaussSum_le` has the hypotheses of the factorization:

- `hζ` is a primitive \(n\)-th root of unity in \(K\);
- every finite place outside \(S\) is tame for \(n\);
- \(\varepsilon\colon\mu_n(K)\to\mathbf C^\times\) is a homomorphism;
- \(\psi\) satisfies `IsKPRankTwoGaussAdditiveCharacter ψ S`: it is continuous, trivial on the
  diagonal image of \(K\), and nontrivial, with conductor \(\mathcal O_v\) at every finite
  \(v\notin S\);
- \(X\) and \(c\ne 0\) are \(S\)-integers, and \(T\) satisfies
  `IsKPRestrictedGaussRepresentativeSet ψ S X c T`.

Under these hypotheses it states

\[
|g(\varepsilon,X,c)|\le\prod_{v\in\mathrm{divisorPlaces}(S,c)}\mathrm{localBound}(X,v,k_v).
\]

The conductor condition is needed for the square-root bound. For \(n=1\) and the trivial additive
character, the local Gauss sum at a simple prime is the number of units of the residue field,
\(q_v-1\).

Everything is in the namespace `Langlands.KazhdanPatterson.KPRankTwoGaussFactor`.

## The trivial bound

The local symbol and the local phase are roots of unity or points of the unit circle
(`norm_localSymbol_le`, `norm_localTerm_le`). So the local Gauss sum at \(v\) has absolute value
at most \(\#(R/I_v)\) (`norm_localGaussSum_le_card`), and \(\#(R/I_v)\le q_v^{k_v}\) by
`card_localQuotient_le`.

## Square-root cancellation at simple primes

Suppose \(k_v=1\) and \(v(X)=1\).

- `isMaximal_localIdeal`: \(I_v\) is a maximal ideal, so \(R/I_v\) is a finite field.
- `localAddChar` is the additive character \(y\mapsto\psi_v(-X\tilde y/c)\) of \(R/I_v\), well defined
  by `localPhase_eq_of_sub_mem` and additive by `localPhase_add`.
- `localUnitHom` is the character \(y\mapsto\varepsilon((c,\tilde y)_v)\) of \((R/I_v)^\times\). It is
  well defined by `localSymbol_eq_of_sub_mem` and multiplicative because the local symbol is
  bimultiplicative (`localSymbol_mul`).
- `exists_localPhase_ne_one`: the additive character is nontrivial. The element \(x_0=-X/c\) has
  \(v\)-adic valuation \(\exp(1)\), so it is not \(v\)-integral. The additive character has
  conductor \(\mathcal O_v\), so some \(v\)-integral \(y\) has \(\psi_v(x_0y)\ne 1\).
  `exists_integer_approx` gives an algebraic integer \(x\) with \(x-y\in\mathfrak p_v\). Then
  \(x_0(x-y)\) is \(v\)-integral, so \(\psi_v(x_0x)=\psi_v(x_0y)\ne 1\), and \(d=x\) works.

The local Gauss sum is then the Gauss sum (`gaussSum`) of `MulChar.ofUnitHom (localUnitHom ..)`
and `localAddChar`. In `norm_localGaussSum_le_sqrt`, a trivial multiplicative character gives
the Gauss sum \(-1\) (`gaussSum_one_left`). Otherwise `gaussSum_mul_gaussSum_eq_card` with
`star_gaussSum_eq` gives \(|G|^2=\#(R/I_v)\). In both cases \(|G|\le\sqrt{\#(R/I_v)}\le\sqrt{q_v}\).

## The product bound

`norm_kpRestrictedGaussSum_le` takes the norm of the product of local Gauss sums. It bounds each
factor by `norm_localGaussSum_le_sqrt` when \(k_v=1\) and \(v(X)=1\), and by
`norm_localGaussSum_le_card` otherwise, together with `card_localQuotient_le`.

## Reference

[1] D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de
l'IHÉS 59 (1984), §II.3, pp. 129–132.
