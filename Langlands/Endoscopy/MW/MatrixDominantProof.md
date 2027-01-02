# Adapting the representation to a cocharacter

`Langlands.Endoscopy.MW.matrixDominant` proves `MatrixDominantStatement`.

Start with the closed representation $R$ in the given realization.
Containment of complex point images implies containment of subgroup
functors since $\mathbb G_m$ is reduced and locally of finite type.
Thus $i=R\circ j$ for a cocharacter $j$ of the canonical dual.

Fix $w\in W$ and take a lift $g$ implementing its pinned action and a lift
$k$ commuting with all values of $i$. Then $gk^{-1}$ is the image
of a dual group element since both lifts project to $w$. Conjugating
$j$ by this element agrees with applying the pinned action to $j$.
Faithfulness of $R$ gives the equality on complex points, and
reducedness of $\mathbb G_m$ gives equality of morphisms.
It follows from `dualDominant` that the unique dominant representative
of $j$ is fixed by the star action of $q(w)$.

By `starActionContinuity`, the star action is trivial on the open
subgroup $U$ fixing a suitable finite extension. For every absolute
Galois element $\sigma$, density gives $w\in W$ with
$\sigma q(w)^{-1}\in U$. Thus $\sigma$ and $q(w)$ have the same star
action, so $\sigma$ fixes the representative. This uses only the
density of the map $q$.

Finally, if conjugation by $u$ takes $j$ to this dominant representative,
precompose $R$ with conjugation by $u^{-1}$. This preserves closedness
and the point image and carries the dominant representative to $i$.
Conjugating the original implementing lifts by $R(u^{-1})$ supplies
implementing lifts in the same extension for the new representation.
