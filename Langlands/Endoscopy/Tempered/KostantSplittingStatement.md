# Lie splitting factors on rational conjugates of a Kostant value

`Langlands.Endoscopy.Tempered.KostantSplittingStatement` relates the ordinary splitting class in `Weighted.KostantNormalization` to the inverse cocycle used by `Weighted.LieSplitting`.

Let $F$ be a nonarchimedean local field with separable closure $K$ and let $T$ be a torus over $F$. Work with a split pinning in good characteristic, a regular Cartan vector $z$, a `KostantChart` for the action of $B$ on $X$, and a Galois-fixed Kostant value $Y$ for $z$. Use a Lie splitting $S$ at $Y$ with stabilizer identified equivariantly with $T(K)$. Assume that its element $g$ carries $Y$ to the chart point of $z$. For the given principal expansion and root maps, assume that in group coordinates

$$g\,r_\sigma n_\sigma\,g^{-1}$$

is the pinned correction for every Weyl translate realizing the Galois action on $z$ and every reduced word for it.

The inverse splitting cocycle has trivial locally constant cohomology class. For every character $\chi$ of this cohomology group, every Galois-fixed $b\in B$ and every $L\in\mathbb C^\times$, the factor of `S.orbit χ L` at $bY$ is $L$. In particular it equals one when $L$ is the linear root product and the input at every root is the chosen unit denominator, as for root-value $a$-data.

This is a derived normalization for the Lie transfer comparison in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix D.4, pp. 188–189. It uses the Kostant normalization of Kottwitz, *Transfer factors for Lie algebras* (1999), §§5.5–5.9, pp. 136–137, (5.1) and Theorem 5.1. The chart and the identification of the pinned correction are inputs. The conclusion concerns the Lie factor with the discriminant excluded and does not identify matching endoscopic data or include the Whittaker epsilon constant.
