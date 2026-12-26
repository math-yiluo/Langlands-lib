# A twisted frame from charts with a common target

Let $A$ be a real component with twisting automorphism $\theta$. For each $i$ let $p_i$ be a cocycle in $A_{\rm sc}$ and let a pure chart identify the group $B_i$ and its simply connected cover with those of $A$ over the algebraic closure. Write $e_i,s_i$ for these identifications. A `PureChart.Twist` specifies a rational action $\theta_i$ and the image $t_i$ of the chosen origin. The space map $x\mapsto e_i(x)t_i$ intertwines the right actions, and $t_i$ satisfies the descent equation with $p_i$.

Suppose the $p_i$ enumerate exactly once, after projection, the twist-fixed part of the image of $H^1(\mathbb R,A_{\rm sc})$ in $H^1(\mathbb R,A)$. Fixedness of each projected $p_i$ follows from its origin equation. `TwistedFrameStatement` asserts existence of a `TwistedFrame` on these specific groups with these actions. `PureChart.Realizes` prescribes the maps and cochains from $j$ to $i$ as
$$
e_i^{-1}e_j,\qquad s_i^{-1}s_j,\qquad
s_i^{-1}(p_jp_i^{-1}),\qquad e_i^{-1}(t_jt_i^{-1})
$$
where the last entry is the space shift. The frame requires the cocycle and enumeration conditions at **every** index. For a nonempty finite index type `TwistedFrame.toKSpace` uses the whole inner class of the frame for its underlying multiple group.

This is an intermediate form of the construction in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.11, pp. 16–17, and I.3.5, pp. 64–65. It makes explicit the passage from comparisons into one base to the simultaneous twisted K-space laws. It does not require that the base itself occur as a specified chart.
