# Finite families of cosets detecting distributions on a component

Let $H$ be a local group in `Classification` with the designated open subgroup $H^0$. Write `side` for the function taking value zero on $H^0$ and one elsewhere. The complement may be empty. A `SideTest` is a Schwartz–Bruhat function supported on one specified side.

For a linear map $L$ from test functions to a finite-dimensional complex vector space $E$, `CosetBasis` records a compact open level $K\le H^0$ and points $a_j$ on the specified side such that
\[
  L(1_{a_j K})
\]
are linearly independent and span the values of $L$ on that side. The number of points is at most $\dim E$ by `bound`. By `detects`, every linear form on $E$ vanishes on all values on that side exactly when it vanishes on those finitely many vectors. The same points work for every linear form. Right multiplication by an element of $K$ preserves membership in $H^0$, which gives the support assertion `coset_side`.

## Existence

`CosetBasis.exists_level` first extracts independent spanning values from the values on all tests on that side. There are finitely many. Their test functions have a common compact open level of bi-invariance inside $H^0$ and any specified open subgroup. Take any smaller compact open subgroup $K$. The [right invariant expansion](../../Representation/Hecke/RenardTestDecompositionProof.md) decomposes each chosen test into a finite sum of indicators of $aK$ with $a$ in its support. By linearity the image of all tests on the side is spanned by such indicator values. A second independent selection gives the asserted family, including the empty family if all values vanish. `CosetBasis.common` applies the result successively to the two sides, retaining the first spanning property at the smaller level.

This is an internal finite-dimensional refinement of the [component coset argument](ArthurCosets.md). Its application to packet distributions uses the determinant convention of [AGIKMS, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Remark 1.6.2 and §1.10. The selection is existential. It does not compute a level or establish vanishing for any particular packet.
