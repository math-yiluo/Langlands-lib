# Stable geometric torus comparison inside the endoscopic dual group

Let $G$ have a dual model over a number field $F$, write $K=\overline F$, and let $A$ be an elliptic Galois triple with group $H$ and extension $\mathcal H$. Fix a torus choice $a$ of $G$. Assume that the image of its dual embedding $j_a$ lies in $\widehat H$ and that every $\sigma\in\mathrm{Gal}(K/F)$ admits a lift in $\mathcal H$ acting on this embedded torus by `PairLift.act`.

`PairTorusComparisonStatement` gives, for any torus choice $b$ of $H$, an isomorphism $f:T_{b,K}\to T_{a,K}$ and an element $x\in\widehat H$ realizing `AdmissibleVia`. Thus

$$
x j_b(\widehat f(z)) x^{-1}=j_a(z)
$$

for every complex dual point $z$ of $T_a$. For each $\sigma$, the automorphism $\sigma(f)^{-1}\circ f$ of $T_{b,K}$ is induced by conjugation by a point of $H(K)$. In particular the embedding of $T_{a,K}$ in $H_K$ given by $f^{-1}$ and the inclusion of $T_{b,K}$ is stable up to geometric conjugacy.

This is the geometric identification needed for rational torus descent in the existence argument of R. Kottwitz, *Stable trace formula: elliptic singular terms*, Lemma 9.7, p. 396. The individual lifts are the ones supplied by `PairDatumStatement` after realizing the datum by a triple.
