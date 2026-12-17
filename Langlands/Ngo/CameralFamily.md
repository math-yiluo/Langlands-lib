# Equivariant torus values on cameral frames

This is the description on test schemes of the diagonal fixed points in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 2.4.4 and the
root condition on pp. 35–36. The auxiliary torsor and the induced outer
frame also occur in the proof of Proposition 2.5.1 on pp. 37–38.

Fix a parameter $c$ on $T$ and a change of structure group $\delta$.
A member of `families A δ c` assigns to each $U\to T$ and each pair
of a frame and a split lift over $U$ a homomorphism
$X\to\Gamma(U,\mathcal O_U)^\times$. These are split torus points.
Naturality for arbitrary maps of tests expresses that the assignment is a
morphism on the framed cover. For a right translation by $q=(w,e)$ of the
pair, evaluation at $\chi$ becomes evaluation at $w a(\theta(e))\chi$ on
the old pair. This is the diagonal fixed condition with the inverse action
on Cartan points used in `Frame.move`.

The subgroup `rootFamilies` requires value one on the root character at
each geometric lift fixed by its reflection. Only this extra condition uses
geometric tests. The group laws are pointwise. `Frame.outer` retains the
split lift and applies the torsor map to the frame. Its compatibility with
restriction and translation gives `reframe`. Applying it to equality under
a reflection proves preservation of the root condition and hence defines
`reframeRoot`. This construction makes no assertion of bijectivity.
