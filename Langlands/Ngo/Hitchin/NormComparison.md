# Comparing the regular norm in a second group model

Let $K$ be a power of the restricted units and $J_a$ the centralizer on
the curve. Take homomorphisms $q:K\to B'$ and $j:J_a\to B'$ to a common
commutative group scheme. `UnitRestriction.IsNormComparison` requires
that, on tests with a lift compatible with the frame, applying $q$ agrees
with computing the norm in the frame and then applying $j$.

`comparison_of_openNorm` proves this from the equality $q|_O = j|_O\circ
\operatorname{Nm}_O$ on the regular open $O$ under the hypotheses of
`openNorm`. The given frame is the one induced by the lift, as is seen on
its two coordinates. The base change equivalence on points transports the
equality on $O$ to the desired comparison by `openNorm_points`.

`deckNorm_column` computes the norm of a restricted unit $y$ in the column
of a cocharacter $n$. On a character $\chi$, the result is the product
over $g$ of the value of $y$ on the sheet indexed by $g$ raised to
$\langle\chi,\rho(g)n\rangle$. Indeed, summing the exponents over the
basis coordinates reconstructs the pairing by linearity. If the unit is
extended by one from the identity sheet and the other sheets miss it,
`IsNormComparison.column` reduces the product to the identity factor. The
image under $q$ is then the image under $j$ of the cocharacter transition.

The common target allows a change of group model, as in the reduction to
the connected Néron model in Ngô, *Fibration de Hitchin et endoscopie*,
§6, Lemma 6.6, pp. 30–32, for the calculation used in *Le lemme
fondamental pour les algèbres de Lie*, Proposition 4.10.3, pp. 72–73.
This comparison assumes the two homomorphisms and their equality on the
open. It does not construct a Néron model.
