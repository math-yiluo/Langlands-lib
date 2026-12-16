# Descent of a central projection through segment fusion

`realSegmentFusionProjection` proves the following criterion for modules of the real general linear Harish-Chandra pair. Let $D$ be a discrete series induction with weakly decreasing real parts of the parameters, with infinitesimal character $\chi$. Write $R$ for the induction in reverse order. Suppose that there are surjective pair maps
$$
p:U\to H,\qquad u:D\to Y,\qquad q:D\to L
$$
and injective pair maps $e:H\to V$ and $v:Z\to R$, with $L$ irreducible. Suppose $Y$ and $Z$ realize the central projections of $U$ and $V$ at $\chi$, respectively, in the sense of `RealSegmentCentralProjection`. Assume further that every central element taking value one at $\chi$ acts nontrivially on $H$. Then $L$ realizes the central projection of $H$ at $\chi$.

The diagram allows $U$ and $V$ to be tensor products formed before fusing adjacent segments, with $H$ formed after fusion. The criterion assumes the comparison maps, the two projections and the nonvanishing hypothesis.

## Proof

Write the splitting on $U$ as $ab=z_U$, where $a:Y\to U$ and $b:U\to Y$, and that on $V$ as $cg=t_V$, where $c:Z\to V$ and $g:V\to Z$. Here $\chi(z)=\chi(t)=1$. The map $f=pau$ has image containing the image of $z_H$ since $p$ and $u$ are surjective and $p z_U=z_H p$.

Apply `reverseInducedKernel` to $vgef:D\to R$. It kills the proper invariant subspace $\ker q$. Injectivity of $v$ gives $gef=0$ there. But $cgef=t_Vef=ef$ by the character of $D$, so injectivity of $e$ shows that $f$ kills $\ker q$.

The auxiliary lemma `projection_of_factor` now descends $f$ to a pair map $i:L\to H$. Its image contains that of $z_H$, hence it is nonzero. Irreducibility makes $i$ injective and $L$ inherits the character of $D$. Finally `RealSegmentCentralProjection.of_embedding` composes $z_H$ with a linear left inverse of $i$ to obtain a pair map $H\to L$. Its composite with $i$ is the identity on $L$ in one order and $z_H$ on $H$ in the other. The splitting criterion `RealSegmentCentralProjection.of_split` identifies the full generalized character space.
