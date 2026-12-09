# Absolute convergence of the rank-two Gauss sum series

This module proves `summable_norm_kpGaussDirichletTerm`, the absolute convergence for
\(\sigma(\varphi)>3/2\) recorded on p. 132 of Kazhdan–Patterson §II.3 [1]. Its hypotheses are:

- \(n\ne 0\), and `hζ` is a primitive \(n\)-th root of unity in \(K\);
- every finite place outside \(S\) is tame for \(n\) (lies in `kpNumberFieldTamePlaces n`);
- \(\varepsilon\colon\mu_n(K)\to\mathbf C^\times\) is a homomorphism;
- the additive character \(\psi\) of the adeles satisfies `IsKPRankTwoGaussAdditiveCharacter ψ S`:
  it is continuous, trivial on the diagonal image of \(K\), and nontrivial, and at every finite
  place \(v\notin S\) its conductor is \(\mathcal O_v\). This is the character \(e_0\) of p. 129 of [1];
- \(X\ne 0\) is an \(S\)-integer;
- `T : KPGaussRepresentativeFamily ψ S n X` assigns to each class an admissible set of
  representatives at its selected modulus;
- \(\varphi\) has absolute exponent \(\sigma\) (`φ.HasAbsoluteExponent σ`), and \(\sigma>3/2\).

The conclusion is that the norms of the terms `kpGaussDirichletTerm hζ ε ψ X φ T C` are summable
over the classes `KPGaussModulusClass K S n`. The conductor condition outside \(S\) is essential.
Without it the Gauss sum at a simple prime need not be \(O(\sqrt{q_v})\): for \(n=1\) and the
trivial additive character it is the number of units modulo the prime. The proof dominates the series by an Euler
product over the finite places. Everything is in the namespace
`Langlands.KazhdanPatterson.KPRankTwoGaussSummability`.

Notation: \(q_v\) is the absolute norm of the finite place \(v\) (`residueNorm`, with
`two_le_residueNorm`), and for a modulus \(c\), \(k_v\ge 0\) is its order at \(v\notin S\) (the value
of `principalDivisor c` at \(v\)).

## The factor \(\varphi(c)\)

`kpGaussLocalAbsoluteValue_diagonal` shows that the normalized absolute value of a modulus \(c\)
at the places of \(S\) and infinity is \(\prod_{v\in\mathrm{divisorPlaces}(S,c)} q_v^{k_v}\). This is
the product formula (`product_formula`, from `IdeleAbsoluteValue.full_diagonalUnits`) together
with \(|c|_v=q_v^{-k_v}\) at the finite places (`norm_algebraMap_finiteCompletion`). Hence
`norm_onDiagonal`:

\[
|\varphi(c)|=\prod_{v\in\mathrm{divisorPlaces}(S,c)} q_v^{-\sigma k_v}.
\]

## Classes and divisors

`modulusDivisor c` is the divisor of \(c\) at the finite places outside \(S\). Its support is
`divisorPlaces S c` (`support_modulusDivisor`). Two moduli with the same divisor outside \(S\)
lie in the same class (`class_eq_of_modulusDivisor_eq`). Their ratio \(u\) is an \(S\)-unit, and
\(u\) lies in \(U_n(\mathfrak A)\) because both moduli lie in the subgroup of local \(n\)-th powers.
So \(C\mapsto\) `modulusDivisor C.out` is injective on classes (`modulusDivisor_out_injective`).

## The majorant

`weight X σ v k` is \(\mathrm{localBound}(X,v,k)\,q_v^{-\sigma k}\) for \(k>0\) and \(0\) otherwise,
with `localBound` from `KPRankTwoGaussSumBound`. By `norm_coefficient_weight`, the coefficient
`DivisorEulerProduct.coefficient ∅ (weight X σ)` at `modulusDivisor c` has norm
\(\prod_{v}\mathrm{localBound}(X,v,k_v)\,q_v^{-\sigma k_v}\). Hence `norm_kpGaussDirichletTerm_le`
follows from `norm_kpRestrictedGaussSum_le` and `norm_onDiagonal`: the norm of the term of a
class is at most the norm of the coefficient at the divisor of its selected modulus. The bound
`norm_kpRestrictedGaussSum_le` is applied to the representatives `T C` at the selected modulus.
It uses the tame places, the additive-character hypothesis and the representative condition.

## Summability of the weights

`summable_weight` verifies the hypothesis of `DivisorEulerProduct.summable_norm_coefficient`:
the weights are summable over the pairs \((v,k)\) with \(k\ne 0\). Let \(F=S\cup\mathrm{divisorPlaces}(S,X)\).
Outside \(F\) we have \(v(X)=1\) (`valuation_eq_one_of_not_mem`). By `norm_weight_le`, each weight
is at most the sum of two majorants.

- At \(k=1\): `firstMajorant` is \(q_v^{-(\sigma-1/2)}\), plus \(q_v^{1-\sigma}\) when \(v\in F\)
  (`weight_one_le`). It is summable over \(v\) by `HeckeEulerProduct.summable_absNorm_rpow`, since
  \(\sigma-1/2>1\), and since \(F\) is finite (`summable_firstMajorant`).
- At \(k\ge 2\): the weight is \(q_v^{-(\sigma-1)k}\le q_v^{-2(\sigma-1)}\,r^{k-2}\) with
  \(r=2^{-(\sigma-1)}<1\) (`residueNorm_rpow_neg_mul_le`, `tailMajorant`). This is a product of a
  function of \(v\), summable because \(2(\sigma-1)>1\), and a geometric sequence in \(k\)
  (`summable_tailMajorant`, `Summable.mul_of_nonneg`).

## Conclusion

`summable_norm_kpGaussDirichletTerm` composes the summable family of coefficient norms with the
injection `modulusDivisor_out_injective`. It then compares the terms with
`Summable.of_nonneg_of_le`, using `norm_kpGaussDirichletTerm_le`. The injectivity of
\(\varepsilon\) is not used.

## Reference

[1] D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de
l'IHÉS 59 (1984), §II.3, pp. 131–132.
