# Conjugating aligned endoscopic data

`PairFiniteness.aligned_equivalence` is the matrix comparison used to
pass from two-term classes to pairs in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.7.5 (1).
It uses the notion of equivalence in `Endoscopy.Data.EndoscopicDatum`
from vol. 1, I.1.5. Write $k,l$ for the coordinate matrices of the two
data and $e$ for the common embedding of the dual torus.

## A common representative

First suppose both data are aligned with the very same cocycle.
Use the same lift of its second component in both element formulas.
Conjugation by $a=l^{-1}k$ takes the first endoscopic element to a
central multiple of the second.

Since $k$ and $l$ lie in the ambient dual group, so does $a$, and
conjugation by $a$ maps the centralizer of the first endoscopic element
in the ambient dual group inside the centralizer of the second. It is
continuous, and the image of the identity component is preconnected
and contains the identity. By `EndoscopicDatum.dual_eq`, in the form
`EndoscopicDatum.mem_dual_iff`, this maps the dual group of the first
datum into that of the second.

For each $w$, lift the first component at $w$ to $t$ and put
$v=e(t)^{-1} l_w$. The two subgroups contain respectively
$(k^{-1}vk,w)$ and $(l^{-1}vl,w)$. Dividing an arbitrary element of
the first subgroup over $w$ by its displayed lift gives an element of
its dual group. Conjugate this element and multiply back by the second
lift. This gives one inclusion of the conjugated subgroups, and
exchanging the data gives the reverse inclusion.

## Change of representative

Lift a cochain relating two representatives to a torus element $h$.
Replace $k$ by $e(h)k$. If $s$ lifts the new second component then
$h^{-1}s\widehat\theta(h)$ lifts the old one. If $t$ lifts the new
first component at $w$ then $w(h)^{-1}t h$ lifts the old one. The
conjugation formulas for the twist and the Weil lifts in `Frame` give
the two alignment conditions in these new coordinates. Applying the
common representative argument produces the equivalence
$u=l^{-1}e(h)k$, with $luk^{-1}$ in the image of the dual torus.
