# Localization of the inverse image of the neutral centralizer

In the ordinary decomposition of Arthur, *A stable trace formula II.
Global descent formulas*, §1, pp. 11–13, the descendant for central data
is obtained by taking the inverse image of the neutral centralizer in the
quotient. This module derives the local models of this group from the
global model. The full centralizer may be disconnected.

`ComponentLocalization.range_extendHom_neutralι` first identifies two
representatives of the full centralizer over the larger field. One comes
from scalar extension and the given component isomorphism, the other
from the localized point. Pass to their identity components and use the
base change isomorphism for the identity component. Both isomorphisms
respect the inclusions, so the resulting subgroup functors agree.

`represents_localDescendant` expresses the descendant as a preimage.
Base change commutes with the preimage and with the range of the neutral
inclusion. To change coordinates in both ambient groups, test membership
after composing points with the component isomorphisms and use the
commuting square of quotient maps. Precomposition with the inverse
coordinate isomorphism of the descendant preserves representability.

`GlobalDescendant.localDescendant` applies this calculation at every
place in the finite set, transporting the quotient component along the
index equality supplied by the global central extension.
`GlobalDescendant.isLocalization` verifies that these inclusions are
the prescribed localizations of the original global map.
