# Finite free quotients using affine neighborhoods

`FiniteFreeSchemeAction.effectiveQuotientOfHasFiniteAffineNeighborhoods`
constructs the effective scheme quotient of a finite free action on a
separated scheme whose finite sets of points lie in affine opens. The
proof takes an affine neighborhood of the finite orbit and intersects
its translates. The intersection is affine by separatedness and
invariant because multiplication permutes the translates. This gives
the hypothesis of the Library's effective-quotient construction from
invariant affine neighborhoods.

`FiniteFreeSchemeAction.EffectiveQuotient.desc_properties` proves that
the descended morphism to a locally Noetherian scheme is separated
and of finite type if the invariant source morphism has those
properties. It uses descent of separatedness
along the surjective universally closed quotient and descent of local
finite type along the finite faithfully flat quotient. For
quasi-compactness the inverse image of a compact open under the
descended morphism is the continuous image of its compact inverse
image upstairs.
