# Exponential coordinates on positive weight spaces: proof

`raoExponential` proves [`RaoExponentialStatement`](RaoExponential.md), the
exponential coordinates on positive weight spaces used by Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5. The exponential
$E(x)$ is defined as the unique point of the [series graph](LocalExponential.md)
over $i(x)$. The exponential coordinates of the unipotent group are not
transported; unitriangular coordinates on it serve only to show that each of its
rational points is an exponential.

## The dynamic unipotent subgroup

Let $U$ be `Dynamic.Affine.unipotentScheme χ`, with closed inclusion
$j$ = `Dynamic.Affine.unipotentHom χ` representing `Dynamic.unipotent χ`
(`Dynamic.Affine.isRepresentedBy_unipotentHom`,
`Dynamic.Affine.isClosedSubgroup_unipotentHom`). It is smooth by `dynamicSmooth`
and unipotent by `Dynamic.isUnipotent_of_isRepresentedBy_unipotent`.

- `weightsFrom_one_eq` rewrites `RationalLie.weightsFrom χ 1`, the sum of the
  weight spaces of weight $m\ge 1$, as the sum over natural $n$ of the weight
  spaces of weight $n+1$.
- `range_targetMapLinear`: for any representative $j$ of `Dynamic.unipotent χ`,
  the image of `Lie.targetMapLinear j F` is `RationalLie.weightsFrom χ 1`. A
  tangent vector of $G$ lies in that image exactly when its dual-number point
  lies in the represented subgroup (`SubgroupFunctor.mem_range` and
  `mem_lieKernel_of_comp`). By the third part of `dynamicLie`, that holds exactly
  when the vector lies in the positive weight spaces.

So each $i(x)$ is $j_*(Z)$ for a tangent vector $Z$ of $U$.

## Nilpotence and the series

- `kernelDifferential_pow_eq_zero`: if $H$ is unipotent and $j:H\to G$, then for
  every representation $\rho$ of $G$ of dimension $n$ one has
  $d\rho(j_*Z)^n=0$. The differential of $\rho$ at $j_*Z$ is the differential of
  the restriction $\rho\circ j$ at $Z$ (`MatrixRepresentation.tangentMatrix_restrict`),
  and `MatrixRepresentation.tangentMatrix_pow_eq_zero_of_isUnipotent` applies to
  $\rho\circ j$.
- `hasSum_uexp`: if $N^n=0$, the exponential series of $N$ has sum the truncated
  exponential `Unipotent.uexp F n N`, since all later terms vanish.
- `existsUnique_of_nilpotent`: a tangent vector with nilpotent differentials in
  every representation has a unique Lie exponential, by
  `LocalExp.exists_rational_exp`. The uniform structure, the nonarchimedean ring
  structure and the Hausdorff property of the local field that this lemma needs
  are supplied locally.
- `isLieExponential_zero`: the identity is the Lie exponential of $0$.

## The main theorem

`raoExponential` takes for $E(x)$ the unique Lie exponential of $i(x)$. So
$g$ is a Lie exponential of $i(x)$ exactly when $g=E(x)$. Uniqueness of sums
gives $\rho(E(x))=\exp_n(d\rho(i(x)))$, the truncated exponential, in every
$n$-dimensional representation.

- **Identity and inverses.** $E(0)=1$ by `isLieExponential_zero`. The matrices of
  $E(-x)E(x)$ are $\exp_n(-N)\exp_n(N)=1$ (`Unipotent.uexp_neg_mul_uexp`), so
  $E(-x)E(x)=1$ by `LocalExp.rational_ext`.
- **Equivariance.** By `exponentialNaturality`, $q^{-1}E(x)q$ is a Lie
  exponential of $\operatorname{Ad}(q^{-1})i(x)$, which is $i(y)$ by hypothesis.
- **Values in $U(F)$.** For $i(x)=j_*Z$, the vector $Z$ has nilpotent
  differentials in every representation of $U$, hence a Lie exponential $g$ in
  $U$. Its image $j(g)$ is a Lie exponential of $j_*Z$ in $G$
  (`IsLieExponential.map`), so $E(x)=j(g)$ lies in the range of $j$, which is
  `RationalPoint.unipotent χ`.
- **Surjectivity.** `exists_isLieExponential` shows that every rational point
  $u$ of a unipotent group of finite type $U$ is a Lie exponential. Unitriangular
  Hopf coefficients of $U$ (`Algebra.GradedHopf.exists_unitriangular_matrixCoefficients`,
  `Unipotent.UnitriangularCoefficients.mk`) give a closed representation $K$ in
  which the logarithm of $K(u)$ is the differential of a tangent vector $Z$
  (`lieEquiv`, `logPoint`). The Lie exponential $g$ of $Z$ has
  $K(g)=\exp_n(\log K(u))=K(u)$ (`rationalMatrix_expPoint`, `expPoint_logPoint`),
  so $g=u$ (`rationalMatrix_rep_injective`). If the image of $i$ is all of
  `RationalLie.weightsFrom χ 1`, every $j_*Z$ is some $i(x)$, so each point of
  $U(F)$ is some $E(x)$.
- **Closed embedding.** A closed linear embedding $\rho_0$ of $G$ of dimension
  $N$ (`affineLinearEmbeddingStatement`) is a closed embedding on rational
  points (`MatrixRepresentation.isClosedEmbedding_rationalMatrix`), and its
  differential is injective (`Lie.kernelDifferential_injective`). So
  $D=d\rho_0\circ i$ is injective and has a linear left inverse $L$. The map
  $f(g)=L(\log_N\rho_0(g))$ is continuous (`Unipotent.continuous_ulog`,
  `Unipotent.continuous_linearMap_matrix`) and $f(E(x))=x$ by
  `Unipotent.ulog_uexp`. $E$ is continuous because $\rho_0\circ E$ is: its matrix
  is $\exp_N(D(x))$ and the matrix of its inverse is $\exp_N(D(-x))$
  (`Units.continuous_iff`). Since rational points are Hausdorff
  (`rationalPoint_t2Space`), a continuous map with a continuous left inverse is a
  closed embedding (`Function.LeftInverse.isClosedEmbedding`).
- **Matrices.** In an $n$-dimensional $\rho$, $d\rho(i(x))^n=0$ as above and
  $(\rho(E(x))-1)^n=0$ by `Unipotent.uexp_sub_one_pow`. Let $M$ be the matrix of
  linear polynomials $\sum_k X_k\,d\rho(i(e_k))$. Then $M$ evaluates at $x$ to
  $d\rho(i(x))$ (`LinearMap.pi_apply_eq_sum_univ`). The polynomial matrix
  $p=\exp_n(M)$ evaluates to $\rho(E(x))$, because evaluation is an algebra map
  and commutes with the truncated exponential (`Unipotent.map_uexp`).
