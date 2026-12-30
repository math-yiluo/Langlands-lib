# Transfer on the surviving twists of a frame

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 152–155, a compact contribution is expanded on smaller Levi groups, and a nontrivial inertia character gives cancellation. Here the [descent from a hit](PinnedHitFrame.md) fixes both the surviving twists and the finite family of lower Lie classes used in that argument.

For a frame `H` and regularity of its reference vector, `HitFrame.LocalTransfer` asks for a [compatible covering chart](PinnedHitPosition.md) at one survivor. It also asks for the full transfer there, a Jordan pinning, an unramified torus on the indicated side and neutral roots in the target chart. `inertiaFamily` uses the chart's computed exponential position at each survivor, with exactly the classes and labels of `H.family`. The equality of the labels is definitional.

`FrameTransfers` requires the reference test and these local data only for frames meeting the unit when no integral position exists. Given a hit on a matching point, `frame_exclusion` obtains a Jordan decomposition and a frame by `hit_decomposition`. The frame supplies regularity of the diagram fibre. By `supported_iff`, failure of the integral support test rules out every integral position. Choosing local transfers now gives an inertia family. `ramified` uses the torsion-coordinate hypothesis to detect ramification for these full twists. Finally `FullExclusion.zero` gives vanishing of the transferred sum, including the case in which all matching classes miss the unit.

This reduction assumes the torsion-coordinate statement and `FrameTransfers`. It does not establish the local chart or transfer identities.
