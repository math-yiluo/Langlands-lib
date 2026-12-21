# Picard affine rank on the pointed anisotropic chart

`PointedPicardAffineRankStatement` isolates the implication from the geometric comparisons of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.8.4–4.9.4, pp. 69–70, to the rank interpretation of the levels in §5.6.6, p. 101. It uses the open and the component criterion of §6.1.

Let $f$ forget the fixed mark and let $l$ map the regular base to the original regular base. On the pointed inverse image $Q$ of an anisotropic open $U$, put $p=l\circ f\circ\iota_Q$. Let $\Delta_0$ be `cameralDelta` on the original base, calculated with its split cameral family, deck sections and lattice action. Assume that $\Delta_0$ is invariant under extensions of algebraically closed fields. The construction permits distinct universes for the Weyl group, twisting group and lattice.

For $b:\operatorname{Spec}K\to Q$ with $K$ algebraically closed, set $t=p\circ b$. The curve $Y$ is `testCurve` over $t$ and $H$ is `testCentralizer` for the original group $J_0$ along the original regular parameter at $t$. In the twisted application one takes the full $D$-twisted regular centralizer for $J_0$. The statement gives anisotropy of $H$ and the following conditional conclusion.

`PicardDefectComparison Y H d` supplies a change of structure group, unframed source and target presentations, the stack kernel presentation, the geometric comparisons of `PicardKernelComparison`, and the independent stack-kernel dimension `HasGlobalDefect` equal to $d$. Given these data for $d=\Delta_0(K,t)$, the unframed Picard group has affine rank $d$. If the underlying point of $b$ belongs to the inverse image of the level $m$, the affine rank is $m$.

This implication applies point by point. It does not deduce the finite unramified fixed torus condition of §4.8.4 from anisotropy. In the source application, the change of group is the map to the Néron model, the geometric comparison requires control of stabilizers, and the dimension input is §4.9.4. The statement leaves these inputs explicit. It makes no assumption on the rank of a rigidified presentation.
