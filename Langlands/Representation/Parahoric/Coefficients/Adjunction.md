# Parahoric induction as a right adjoint

Let $G,L$ be profinite of invertible pro-order over $k$, and let
`D : Parahoric.Pair ι`. Write $R,I$ for `Coefficients.res D hG` and
`Coefficients.ind D hG`. No product condition is needed for
`rightAdj D hG hL`, the adjunction $R\dashv I$ on the full smooth
categories. The explicit equivalence `rightHom` is given by

$$
  a:RN\longrightarrow M \quad\longmapsto\quad
  [x\mapsto(g\mapsto a(e_U e_V gx))]:N\longrightarrow IM.
$$

To see that these functions belong to the required image, extend $a$
from $RN$ to the pullback of $N$ and apply `standard` to the coefficient
map of this extension. `standard_natural` gives the displayed formula,
independent of the extension. Evaluation at $1$ and surjectivity of
`project` recover $a$. Conversely, lift any map $N\to IM$ through
`standard` corestricted to its image. Restrict the lift to $RN$ and
evaluate at $1$. The same formula shows that this is a preimage.
`extend_map` and `lift_map` use `Compact.SmoothMaschke.isSemisimpleModule`
on the corresponding group algebra modules, first for $L$, then for $G$.

The formula proves naturality on both sides and remains available as
`rightAdj_apply`. In particular the counit evaluated on $e_U e_V f$ is
$f(1)$ for $f\in IM$ (`rightCounit_apply`).

This adapts `Langlands.Representation.Parahoric.Adjunction` to the field
hypotheses using smooth complete reducibility. Compare Crisp–Meir–Onn,
*A variant of Harish-Chandra functors*, arXiv:1607.04486v1, Theorem
2.15(2), pp. 9–10, and Dat, arXiv:math/0607405v1, §2.5 and Corollaire
2.6, pp. 6–7. The displayed equivalence is proved directly for these
image functors, including when the representations have infinite dimension.
