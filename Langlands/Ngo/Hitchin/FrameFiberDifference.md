# Difference of two lifts to the framed Picard atlas

The quotient in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.5.6 and Proposition 4.5.7 (pp. 62–63), involves a torsor of choices
of frame. Here is the difference calculation on its functor of points.
Fix a field-valued parameter, a mark, a rigidified representation $E$,
and an unframed torsor $Q$ over a test $T$. Let $M$ denote the group
at the mark.

For $Z\to T$, `FrameLift` consists of a map $a:Z\to E$ and an
isomorphism $i$ from the unframed universal family restricted along $a$
to the restriction of $Q$. For two lifts $c=(a,i)$ and $d=(b,j)$,
`frameDifference` is the [atlas label](FrameActionChart.md) of
$j^{-1}\circ i$. It is an element of $M(Z)$. It is the identity when
$c=d$, and `frameDifference_trans` gives
$$
  \Delta(c,e)=\Delta(d,e)\Delta(c,d).
$$
This follows by cancelling the intermediate isomorphism and applying
the label composition law. `frameDifference_natural` commutes with
restriction in the slice over $T$. The proof first computes the
composite of the two restricted isomorphisms using `pullIso_symm` and
`pullHom_comp'`. The label then pulls back by `chartLabel_pullHom`.

Suppose the coefficient group is smooth. The action of $\Delta(c,d)$
sends $a$ to $b$ by `frameDifference_smul`. For fixed $c$ the map
$d\mapsto\Delta(c,d)$ is a bijection `differenceEquiv`. Equal scalars
give equal target points, then equal arrows by injectivity of the
label, and finally equal isomorphisms by cancellation. Conversely, a
scalar $g$ determines an arrow from the object at $a$ to the one at
$g\cdot a$. Composing its inverse with $i$ constructs the second lift.
The initial lift is an argument to the bijection, so this calculation
applies without choosing a global frame for $Q$.
