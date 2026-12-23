# Evaluating a translate on one puncture

For the modification description of the action in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §4.15.1, pp. 84–86, one needs to
compare the point on a translated modification with the two input points.
This module gives that comparison for a span from a puncture `K` to an
open `U` and a disc `D` over the family. The span can be arbitrary.

`HiggsFiber.DiscTorsor` and `DiscModification` are structured arrow
categories for the two sorts of modifications. Their reference objects
come from `I` and `P` on the family. `OpenFrames` uses direct pullback
to `U`. For a frame action `F`, a `FramedDisc` records a torsor `R`, a
pair `Q`, their open frames and three isomorphisms from the modifications
`L`, `M`, `N` to the direct restrictions of `R`, `Q` and the twist of
`Q` by `R`. The last frame is obtained from the first two by `F`.

For any quotient model `W` of the twist of the two restricted torsors,
`FramedDisc.compare` composes the disc part of the last isomorphism with
`HiggsFiber.discComparison`. As a morphism of quotient objects this
comparison respects the descended field.

`FramedDisc.compare_apply` takes `F` from `restrictedFrames`. This uses
regularity of `P` on `U`, local relatedness to all objects of the open
fibre and a section of the restriction of `I`. Evaluate `N` using any
puncture point of the reference bundle. Its image under `compare` is the
class in `W` of the point of `L` from the given section and the point of
`M` from the same reference point, both transported by the input
isomorphisms. Naturality of `torsorPoint` and `pairPoint` reduces the
calculation to `disc_frame_apply` for direct restrictions.
