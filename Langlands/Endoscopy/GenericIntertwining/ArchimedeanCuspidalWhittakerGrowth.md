# Continuous functionals on smooth vectors along unitary orbits

This file bounds a continuous functional on the smooth vectors of a unitary Hilbert representation along an orbit. Let $\sigma$ be a unitary Hilbert representation of a real reductive group and $\ell$ a complex-linear functional on its smooth vectors that is continuous for the Fréchet topology (`IsContinuousOnSmoothVectorsFrechet`). `exists_norm_action_le` gives a finite set $S$ of words in the Lie algebra and $C\ge 0$ such that for all $g$ and all smooth $v$

$$
|\ell(\sigma(g)v)|\le C\sum_{X_1\cdots X_k\in S}\bigl\|\sigma\bigl(\operatorname{Ad}(g^{-1})X_1\bigr)\cdots\sigma\bigl(\operatorname{Ad}(g^{-1})X_k\bigr)v\bigr\|.
$$

Here the iterated derivative is `iteratedLieDerivativeFrechet` along the word `Xs.map (R.adjoint g⁻¹)`. Continuity bounds $\ell$ by a constant times a finite sum of a continuous seminorm $p$ of derivatives. A continuous seminorm on a normed space is bounded by a multiple of the norm (`Seminorm.bound_of_continuous_normedSpace`). Derivatives of a translate are translates of derivatives along the adjoint-transformed word (`iteratedLieDerivativeFrechet_action`), and $\sigma(g)$ preserves norms by unitarity.

## Expanding words in a basis

The rest of the file collects facts about iterated Lie derivatives of smooth vectors in a Fréchet representation:

- `iteratedLieDerivativeFrechet_append`: derivatives along a concatenated word compose.
- `iteratedLieDerivativeFrechet_mem`: derivatives of smooth vectors are smooth.
- `iteratedLieDerivativeFrechet_add`, `iteratedLieDerivativeFrechet_smul`, `iteratedLieDerivativeFrechet_sum_smul`, and the linear map `iteratedLieDerivativeSmooth`: on smooth vectors an iterated derivative is complex-linear.
- `lieDerivativeFrechet_eq_sum_basis`: the derivative along $Y$ is $\sum_i b^*_i(Y)$ times the derivative along the basis vector $b_i$.
- `Module.Basis.exists_sum_abs_repr_le_norm`: for an injective linear map $j$ into a finite-dimensional normed space, $\sum_i|b^*_i(Y)|\le L\|j(Y)\|$.
- `seminorm_iteratedLieDerivativeFrechet_append_le`: for any seminorm $q$ and words $P$, $Y_1\cdots Y_k$,

$$
q\bigl(D_{P\,Y_1\cdots Y_k}v\bigr)\le\prod_{l}\Bigl(\sum_i|b^*_i(Y_l)|\Bigr)\sum_{J:\{1,\dots,k\}\to I}q\bigl(D_{P\,b_{J(1)}\cdots b_{J(k)}}v\bigr).
$$

  The proof is by induction on the suffix, expanding its first letter in the basis.

The module `ArchimedeanCuspidalConvergence` uses these together. The letters $\operatorname{Ad}(g^{-1})X$ are expanded in a fixed basis, and their coordinates are bounded by the norms of the adjoint operators.
