# Descending the comparison of real covers

`Langlands.Endoscopy.Cover.realGroup` proves `RealGroupStatement` by a presentation argument following Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Corollaries 2.9.5 and 2.9.6, p. 44. It uses the explicit classical quotient and restriction hypotheses of `RealPresentation`.

Write $Q=A\times_T H$, and let $d:Q\to X$ be the classical quotient. By `realTorus` there is a continuous map $g$ from $A$ to the torus cover, over $T$, with the stated compact evaluations. Apply `toFamily` to $g$, retain the $H$ coordinate, and pass to the presentation quotient $E$. Composing with the map from $E$ to its central pushout $R$ gives a continuous homomorphism $b:Q\to R$.

On the period of $m\in M$, `image_period` computes the value in $E$ by precomposing the real torus kernel character with the first projection of hypercocycles. Precomposition with the central pair map therefore restricts along $p^*$. By the naturality in `realKernel`, $b$ takes that period to the real kernel inclusion of the class of $p(m)$, viewed inside $R$.

Fix $u\in U$. Take the supplied lift $(a,i(u)^{-1})$ in the kernel of $d$. Multiply the lifted pair in the full presentation by the defining relation $(\sigma(u)^{-1},i(u))$. Only a kernel element remains. To see that this element dies in $R$, evaluate it at any central pair $(p^*t,1)$. Choose a bounded cochain over $p^*t$ by bounded lifting. For this pair the correction factor in `correctedCocycle` equals one, so the corrected cocycle is the ordinary restriction of that cochain. The character restriction hypothesis, the evaluation of $g$ and the splitting formula for $\sigma$ give identical circle values. Their ratio is one. This proves `image_relation`.

For any $x\in\ker d$, exactness gives $i(u)$ as its $H$ coordinate for some $u$. Multiplication by the preceding lift leaves a period still in $\ker d$. Its projected class is zero by injectivity of the classical kernel inclusion. The period formula now shows $b(x)=1$. Thus `factor` descends $b$ along $d$. The descended map is continuous by the quotient topology, unique by surjectivity, and has the required formula on all periods by surjectivity of $p$ and of the coinvariant projection.

Finally `dualPullbackExact`, `presentation` and `compactPushoutAt` give topological exactness for $R$. The descended map covers the identity on $G$, so `realPushout` proves injectivity and the compact and finite pushout assertions.
