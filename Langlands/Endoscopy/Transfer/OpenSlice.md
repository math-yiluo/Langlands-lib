# Local openness of twisted semisimple descent

`Langlands.Endoscopy.Transfer.Descent.OpenSliceStatement` concerns a
[semisimple slice](SemisimpleDescent.md) over a nonarchimedean local field
of characteristic zero. Write $p$ for its base point and $j$ for the
embedding of $M$ as the identity component of the twisted centralizer.
The ambient group is connected reductive and the twist has finite
geometric outer order.

For all $z$ in some neighborhood of $1$ in $M(F)$, take any neighborhoods
$U$ of $1$ in $G(F)$ and $W$ of $z$ in $M(F)$. Then

$$
\{g^{-1}j(x)p\theta(g)\mid g\in U,\ x\in W\}
$$

contains a neighborhood of $j(z)p$. Both $U$ and $W$ may depend on $z$.

This generalizes the local image argument of
[`RegularSlice.near`](../SimultaneousTransfer/RegularSlice.md) to a
possibly singular point and allows control of the conjugator. The
relevant differential facts are `TwistedSemisimple.ker_displacement`
and `fixedTangent`. They give the complementary moving and fixed
directions at the origin, the latter already coming from the neutral
component. This is the downstairs openness used in the study of
[auxiliary tubes](SliceTube.md).
