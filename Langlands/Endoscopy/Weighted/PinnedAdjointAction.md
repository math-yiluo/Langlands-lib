# The adjoint torus action on the covering integral

For the ramified case of Waldspurger §5.4, `AdjointSquare` specifies
a common integral adjoint quotient of the centralizer and its simply
connected cover, together with the agreement of its restriction to
the covering Levi with the map of the pinned diagram.

`DiagramAdjointMap.through_levi` lifts the pinned adjoint torus
isogenously to a torus of the ambient covering group. Its image
centralizes the defining cocharacter after projection, hence already
centralizes the cocharacter upstairs by reflection of torus
centralizers under a central isogeny. Representability of the standard
Levi factors the lift through that Levi.

`AdjointSquare.lifted` transports this lift through the commuting
square to the original Levi. It follows that the induced automorphism
fixes the torus defining the Levi, so `weightedMotion` supplies the
action preserving the integral. On the covering group, the generic
adjoint map is a central isogeny by semisimplicity. Its differential
is injective in characteristic zero. `action` compares both Lie
actions after that differential, where each is conjugation by the same
adjoint point.

`ramified` thus obtains vanishing of the transferred sum from the
square, the integral family, a shifted class with nontrivial barred
inertia, the induced torus coordinates, the original compact unit
measures at that twist and the comparison of transfer sums. No
additional action on the integral is assumed.
