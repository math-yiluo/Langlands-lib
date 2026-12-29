# Packet charts with prescribed residual reflections

`OrderedChartConstructionStatement` gives existence and uniqueness of the
family of `PacketCoordinates.Chart` used for normalized induction. The index
$x$ ranges over co-tempered parameters at $G$ or of strictly smaller standard
degree, and $p$ ranges over all presentations of $x$. The statement fixes
the operators $R$, packet coordinates $A$, and index-two data $I$ on all
full even orthogonal rows except the split zero-dimensional endpoint.

`withFamilyConjugation` retains the base key and block representatives of
$A$. It uses trivial conjugation in the orthogonal and symplectic cases and
the lift chosen for `quadraticAction` in the unitary case. `UsesReflections`
requires the parabolic element of every lift, for every action, to equal
`residualPoint`. This is the Levi image of the identity on the linear factors
and the chosen residual reflection when the residual row has index-two data.
In the remaining cases the element is the identity. `PreservesReflection`
assumes that each of those reflection images lies outside the target identity
component.

The assertion is internal to the packet description. Common `BlockModels`
and `Presents` for all keys allow the triviality of the Deligne action to be
read at the base key and on residual blocks. `CatalogConditions` supplies
parity and self-duality, and invariance of dimension under conjugate duality
supplies the even central determinant. The index-two data, connectedness in
the other families and `TrivialEndpoint` make the prescribed component
function multiplicative. These are the row and block conditions in
`PacketStage`. Uniqueness concerns charts with this fixed conjugation and
these prescribed lifts. It asserts neither existence of splittings nor an
analytic comparison of intertwining operators.
