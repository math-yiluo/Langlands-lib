# The annihilator of the locally liftable subgroup

`TorusVariationStatement` expresses the duality calculation in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), proof of Theorem 6.6, (6.6.1), pp. 382–383, for an elliptic maximal torus $T$ and its preimage $T_1$ in the simply connected cover. The derived subgroup is assumed simply connected. Put $B=\bar F\otimes_F\mathbb A_F$ and let $i:T_1\to T$ be the natural morphism.

`IsTorusVariation` describes the image of

$$\ker[H^1(F,T_1(B))\longrightarrow H^1(F,T(B))]
\longrightarrow H^1(F,T_1(B)/T_1(\bar F)).$$

It requires a locally constant cocycle $b$ in $T_1(B)$ mapping to $\sigma\mapsto t\,\sigma(t)^{-1}$ for some $t\in T(B)$. This is the coboundary of $t^{-1}$. Reduction of $b$ modulo diagonal points must represent the given class.

The assertion identifies this image with the annihilator of $\mathfrak K(T/F)$ under `HasAdelicTorusValue`. The explicit duality input is `GlobalTorusTateNakayamaStatement`. In the notation of §6.6 this is the torus contribution from the first kernel in (6.6.2). Its interpretation by the sum of local pairings and the effect of quotienting by the diagonal are the torus cases of Lemma 2.4, Corollary 2.5 and Proposition 2.6, pp. 376–377. The assertion concerns only the torus cohomology. Realizability of a change by adelic conjugation is a separate orbit question.
