# Stable matching on multiplier-one charts

`RelativeProduct.kernel_matching` gives the orbital part of the reduction
to unitary similitudes in Clozel (1990), §6.1, pp. 282–285. It uses group
isomorphisms to the two multiplier-one subgroups, identifying the given
fibres and intertwining the twist with `kernelAction`. The ambient spherical
extensions must satisfy `TensorIdentity`, namely equality of their sums of
products of Satake transforms in finite tensor expansions, with the upper
characters pulled back by the torus norms.

`OrdinaryTransport` and `TwistedTransport` specify the required measure
comparison at each given representative. For any tuple of matrix
conjugators to the representative or to its norm, a measurable map must
carry the given reference measure to the centralizer measure and act by
those conjugators on matrices. The twisted formula first extends scalars.

The proof chooses local Haar measures at the reference point and local
families with twisted representatives of multiplier one. Their products
have compatible centralizer maps. Disintegration at the base point gives
a single positive factor comparing the chart reference measure with the
intersection measure. For each chart representative above an ambient
representative, compose the ambient conjugator with the inverse matrix
of the element realizing this change of representative. The ordered norm
formula gives the conjugation identity on the twisted side. The two
transport hypotheses then identify the centralizer maps on points.

Applying `stable_chart_transport` twice gives integrability on both charts
and identifies both stable sums with the same factor times the respective
ambient sums. The local regular matching hypothesis and `TensorIdentity`
give equality of these ambient sums by `RelativeProduct.matching`.
