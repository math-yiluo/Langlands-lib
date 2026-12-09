# Finite étale covers of tame refinements

The finite continuous action on the refinements of a fixed coarse orbit is realized by a finite étale cover over a connected locally Noetherian base. The geometric finite étale equivalence constructs the cover from the action at one point. Transport extends the fibre identification to every geometric point. Equivariance at the chosen point gives compatibility with all paths by comparing the chosen paths with the path being evaluated.

For a connected test scheme over the base, `testHomEquiv` identifies maps into this cover over the base with refinements on the pulled-back tuple. It identifies both sides with the same fixed points of the test scheme's fundamental group. Pulling back a lift composes the map to the cover, and `homTupleCompIso` compares the resulting fine tuple with the pullback of the fine tuple from the original lift. An isomorphism at the coarse level transports any fine level to a refinement on the chosen coarse tuple.

The action comes from the prime-to-\(p\) torsion systems, which are finite étale because their orders are invertible on the base. This gives the refinement construction used for the level maps in §6, p. 392. [Kottwitz, *Points on some Shimura varieties over finite fields*](https://doi.org/10.1090/S0894-0347-1992-1124982-1)
