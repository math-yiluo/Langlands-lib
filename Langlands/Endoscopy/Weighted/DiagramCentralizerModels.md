# One integral torus for the two connected centralizers

In *À propos du lemme fondamental pondéré tordu*, §4.3, p. 142, Waldspurger
uses the intersections of the ambient and Levi hyperspecial subgroups with
the respective connected centralizers of an integral prime-to-p point η.
The choice recurs in §5.4, p. 153, with η replaced by an integral representative
yηy⁻¹. `DiagramCentralizerModelsStatement` gives the common torus and the
maps between models, strengthening the conclusion of `CentralizerModelStatement`.
It concerns the torus in the choice of a Borel pair. It does not specify a Borel.

The hypotheses are a `TwistedLeviModel` and a `CentralizerPoint` over a
characteristic zero nonarchimedean local field. They include the ambient
bound `WaldspurgerGroupBound`, the stable parabolic with its Levi and the
prime-to-p order in a realization. If the point is the left translate by x
of the twisted origin, [`CentralizerPoint.leviAdjoint`](LeviIntersection.md)
applies the origin action on the Levi followed by conjugation by x. The
restriction square with the ambient adjoint commutes.

Write D for the ambient neutral centralizer `P.D`. The statement gives
existence of the connected fixed subgroup k from L to the Levi and, for
any such k, an intersected reductive model N. **For every such N** there
is a `CentralizerModel` C for D with a compatible map f from L into D.
The map f realizes a split-torus centralizer, and the torus of C maps through
L by a map t whose composite with k agrees with the specified map into the
original Levi. This torus is maximally split maximal in both L and D.

`IsIntersectedModel` holds for D in the ambient group, L in D and the common
torus in each of L and D. Thus the indicated maps extend by closed immersions,
and the inverse images of the integral subgroups agree over the base field
and over its maximal unramified extension. The freedom to prescribe N allows
the model on the Levi side to come from a change of representative.
