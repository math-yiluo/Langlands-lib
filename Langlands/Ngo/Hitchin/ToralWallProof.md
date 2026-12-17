# A root section and its reflection

`Langlands.Ngo.Hitchin.toralWallSection` proves `ToralWallSectionStatement`
from `Langlands.Ngo.Hitchin.ToralWall`. In the proof of Lemma 5.4.8 of
Ngô, *Le lemme fondamental pour les algèbres de Lie* (printed p. 97),
an intersection with a root wall gives a fixed point of a reflection.
Here the wall equation and the fixed point implication hold on arbitrary
test schemes. Finding a zero of the section is a separate question.

## The weight of a root

Fix an outer frame $s$ over $Z$, a toral point $t$ twisted by the line
$D$, and a root $\alpha_i$. On a test $g:Y\to Z$ with line frame $e$,
use the line chart and then the inverse outer chart for $g^*s$ to obtain
a split toral point from $g^*t$. Write $r(g,e)$ for `framedRootValue`
on this data, the value of the linear function of $\alpha_i$.

On a split point, `value_eq` identifies evaluation with applying the
algebra map from the toral algebra to global functions. Both the point
and a unit acting by dilation factor through the spectrum of the global
functions (`specHomEquiv` and `unit_gm`). Thus the affine rule
`δ.linear` gives `value_scale` on any test scheme. Every linear function
scales by the acting unit. By compatibility of dilation with the outer
chart, and naturality of the two charts, `value_change` and `value_pull`
give
$$
 r(g,d) = (e.\mathrm{ratio}\ d)\, r(g,e), \qquad
 k^* r(g,e) = r(g\circ k,k^* e).
$$

## Gluing and testing the section

`localRoot` takes multiplication by $r(g,e)$ on $\mathcal O_Y$ followed
by the inverse frame $e^{-1}$. The factor in the first identity cancels
the change of inverse frame (`expand_change`). The second identity and
`pull_expand` show that the resulting section pulls back along any
$k:V\to Y$ to the section for $g\circ k$ in **any** frame on $V$
(`localRoot_pull`).

Write $D_Z$ for the pullback of $D$ to $Z$. To glue module maps, `raw`
uses the structure module and composition isomorphisms to express a
section on $Y$ as a map $g^*\mathcal O_Z\to g^*D_Z$. The composition
identity `raw_comp` gives the comparison `raw_square` for two routes
around a commutative square. On an overlap one can choose the same
frame for both routes, so the two maps agree under this comparison.
`glue` applies `openCoverHomGluing` to obtain a unique map
$b:\mathcal O_Z\to D_Z$ with the prescribed restrictions. `descend`
checks the formula on every framed test by pulling the cover back to
that test and comparing on each open. Applying this argument to the
pullback of a frame cover of $D$ and composing with the frame gives
exactly `RepresentsRoot`. Uniqueness follows already on the chosen cover.

## Vanishing and the reflection

Suppose $g^*b=0$. It remains zero after any further pullback $k$.
In a frame on the new test, the representing identity makes
multiplication by $r(g\circ k,e)$ zero. Evaluating at one gives
$r(g\circ k,e)=0$ (`value_zero`).

For a split toral point the action on functions uses the inverse
reflection, which equals the reflection. On a linear coordinate indexed
by $m$ its formula is
$$
 \ell_{s_i m}=\ell_m-\langle m,\alpha_i^\vee\rangle\,\ell_{\alpha_i}.
$$
The last term evaluates to zero. The algebra maps therefore agree by
`toralAlgHom_ext`, proving `reflection_fixed`. The outer Weyl chart and
`IsLineTwistedAction` transport this equality back to the twisted point
(`act_fixed`). Finally, naturality carries the reflection and point to
each open of a frame cover of $Y$. Equality there implies equality on
$Y$ by `framed_ext`, including when $Y$ is nonreduced.
