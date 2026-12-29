# Reindexing the exceptional local duals

`Twisted.twistedExceptional` specializes `Epsilon.ExceptionalStatement`
to the regular restriction of the label map. Outside the list of
particular triplets the exceptional set is empty, so that criterion
gives the whole quotient. For a particular triplet the criterion tests
all local quotient duals at labels in $q(\Theta_F)$. A semisimple element
geometrically conjugate to $\eta\in\Theta_F$ has parameter $q(\eta)$ by
`SeparatesTheta`. Conversely, each parameter in the image has such an
$\eta$ as a representative. Apply the criterion at this representative,
using the reverse implication of `SeparatesTheta` for reflexivity.

This [test criterion](TwistedExceptional.md) works for any topology on
the label space. The local dual at $z$ annihilates tests whose regular
orbital values vanish over some neighbourhood of $z$. For instance, if
$z$ is isolated and no regular point has label $z$, every test satisfies
that vanishing condition and the local dual is zero. Passing to geometric
distributions over a semisimple fibre uses the additional hypotheses of
[the support comparison](TwistedSupport.md).
