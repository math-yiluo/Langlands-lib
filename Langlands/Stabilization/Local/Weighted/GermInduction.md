# The finite Levi interval for induction of germs

`GermLeviInterval` records the part of the Levi geometry used in
Mœglin–Waldspurger, vol. 1, II.1.7(5) and II.2.11–13. It indexes Levi spaces
between $R$ and $G$ by inclusion of their split components. Thus the top
index is $R$, the bottom is $G$, and $l\le k$ means that the Levi of $l$
contains that of $k$. The embedding `space` preserves intersections. This
encodes the construction by centralizing the connected intersection of split
tori in II.1.7. The subgroups `center` represent fixed dual centers inside a
common commutative group and increase with the split components. For the
ordinary formula the trivial group suffices.

`coeff stable g r m l` is the complex scalar associated to $d^g_r(m,l)$
when `stable` is false and to $e^g_r(m,l)$ when it is true. It is zero if
$m,l$ are outside the interval from $g$ to $r$.

`induced stable T s g m p γ` is the distribution $X^{L'}_M(\gamma)$ of
II.2.11(2), with $L'$ indexed by $p$. For each $k$ it takes the germ
$g^k_R(\gamma)$, induces it to $p$ by the transpose of constant term
`s p k`, multiplies by the corresponding coefficient and sums. The finite
index type lets the same expression represent the endoscopic and stable
variants by changing the maps and the coefficient choice.
