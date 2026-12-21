# Smoothness across the real polar cut

`PolarSection.smooth_transfer` concerns a covering homomorphism $p$ onto the real two-by-two general linear group, with central kernel. Suppose the character $\chi$ of the kernel takes the value $-1$ on the square of every lift of $-I$. For any smooth bi-orthogonally invariant test $f$, the transfer from `KPArchPolarLift` has a smooth local expression through $p$ near every point $e$. More precisely, some function $F$ smooth at $p(e)$ gives the transfer as $F\circ p$ on a neighborhood of $e$.

Write $L,t,w$ for `lengthParam`, `realTrace`, `realSkew`. The transfer uses the weight $\sqrt{L+t}/(2L)$ on the principal chart. On the opposite chart, `oppositeHalfTransfer` uses

$$\frac{w}{2L\sqrt{L-t}}$$

with the same radial evaluation of $f$. The identity $L^2=t^2+w^2$ gives $\sqrt{L+t}=|w|/\sqrt{L-t}$ there. To see the sign change, choose the transition $z$ from `PolarSection.exists_overlap` in `KPArchPolarOverlap`. Write $g=p(e)$. If $w>0$ then $\sigma(g)=\sigma(-g)z$ and the kernel factors at $e$ and $ez^{-1}$ agree. For $w<0$ the inverse transition applies, so the former factor equals $z^2$ times the latter by centrality. Applying $\chi$ removes the absolute value. When $w=0$ on the opposite chart both expressions vanish. This proves `transfer_opposite`.

The radial evaluation is smooth by `smooth_comp_radialRep`. The proof writes $L$ as the positive square root of the normalized excess plus four. Both chart weights are smooth on their respective domains because their square root arguments are strictly positive there. On each chart the appropriate kernel factor is continuous into a discrete group, hence locally constant. The two charts cover the positive-determinant component, while the transfer vanishes locally over negative determinant.
