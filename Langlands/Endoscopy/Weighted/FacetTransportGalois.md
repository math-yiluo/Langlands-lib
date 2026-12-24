# Galois action on the vectors of a pinned chart

Let `C : PinnedData R P` be pinned data over a nonarchimedean local field `F`
with separable closure `K` (from `Langlands.Endoscopy.Weighted.FacetUnramified`).
The data consist of a group `C.G` over `F`, a Galois pinning `C.p` of its base
change to `K`, root maps `C.m` with unit coefficients, and a `K`-point `C.g` of
`C.G` that carries the split chart to the group. This module computes how
$\sigma\in\operatorname{Gal}(K/F)$ acts on the vectors $\operatorname{Ad}(g)\,Y$.

## The correction of the conjugator

* `cocycle C σ` is the point $g^{-1}\,\sigma(g)$, read as a `K`-point of the
  base change of `C.G` (`Lie.affineBaseChangeEquiv`).
* `smul_g`: $\sigma(g)=g\cdot\texttt{cocycle}\,\sigma$.
* `smul_adjoint`: for a vector $Y$ of the Lie algebra of the base change,
  $$
    \sigma\bigl(\operatorname{Ad}(g)\,Y\bigr)
      =\operatorname{Ad}(g)\,\operatorname{Ad}(\texttt{cocycle}\,\sigma)\,\sigma(Y),
  $$
  where $\sigma(Y)$ is `Lie.baseChangeGaloisEquiv F K C.G σ Y`. This follows
  from `smul_g`, the naturality of the adjoint action (`adjoint_naturality`)
  and `Lie.kernelBaseChangeLinearEquiv_adjoint`.

## Transport of pinned words

* `pointHom σ` is coefficient transport `KostantGalois.point σ` on `K`-points
  of a base change, packaged as a monoid map (`pointHom_apply`).
* `simplePerm C σ h` is the permutation of simple roots induced by a
  pinning-preserving $\sigma$ (`KostantGalois.PreservesPinning`); its values
  are given by `(C.p.galoisAction σ).indexEquiv` (`simplePerm_val`).
* `point_word`: given `PinnedLiftGaloisStatement` and an invertible Weyl
  order, transport of a word $n_l$ of pinned simple lifts is the word of the
  permuted letters. Since `pointHom` is multiplicative, it suffices to apply
  `PinnedLiftGaloisStatement` to each letter.
* `galois_vector`: under the same hypotheses,
  $$
    \sigma\bigl(\operatorname{Ad}(n_l)\,e_j\bigr)
      =\operatorname{Ad}(n_{\sigma(l)})\,e_{\sigma(j)}.
  $$
  The proof combines `point_word` with the Galois equivariance of the adjoint
  action (`KostantGalois.adjoint_point`) and with the clause
  `PreservesPinning.simple`, by which $\sigma$ permutes the pinned simple root
  vectors.
