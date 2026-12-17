# The open of smooth cameral parameters

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.7, pp. 64–66,
relates transversality of the discriminant to smoothness of the cameral
curve and uses connectedness to deduce irreducibility after splitting.
Here we construct an open directly from the relative smooth locus.

Write $p$ for `cameralProjection X π a`, the cameral scheme over the
parameter scheme $A$. When the curve is proper over the ground scheme
and $π$ is finite, $p$ is proper. For locally noetherian $A$ it is locally
of finite presentation. Define `smoothCameralOpen X π a` by removing from
$A$ the image under $p$ of the complement of its smooth locus. Membership
means that $p$ is smooth at every point over the parameter.

`cameralProjection_isPullback` cancels one pullback square for $π$ and
pastes the result with the base change square for the curve. If a test
maps into the open, its induced map of cameral schemes factors through
the smooth locus. Pulling back the restriction of $p$ to that locus
therefore gives a smooth morphism. For a represented base of sections,
`smooth_cameral_of_mem` applies this argument at the classifying point
of a rational parameter. Nonemptiness of this open and its comparison
with the transversality condition require further geometric arguments.

For a rational parameter with smooth cameral curve, the split cameral
cover associated to an étale map is also smooth over the field. Its
stalks are domains and its scheme is locally noetherian, so connectedness
implies irreducibility. `irreducible_splitCameral_of_smooth` takes the
connectedness of this split cover as a hypothesis, isolating the step
from Proposition 4.6.1 to Corollary 4.7.4.
