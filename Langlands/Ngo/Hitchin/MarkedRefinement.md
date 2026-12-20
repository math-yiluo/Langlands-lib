# Shrinking the étale neighbourhood of a mark

`MarkedModification.shrink` constructs a refinement for any open immersion
into the étale piece through which the marked lift factors. This is a local
geometric step in using a chosen component for the marked-point calculation
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3,
pp. 72–73. It follows from pullback properties and applies to any closed
mark, including a nonreduced mark.

The square of the two lifts over a monomorphism is cartesian. Pasting it
with the original marked square gives `cartesian_restrict`. The reduced
complement of the open piece factors through the closed mark by the support
criterion for vanishing ideals. Pulling the cartesian square back along
this factorization proves `excision_restrict`.

The new overlap is the pullback of the old one along the open immersion.
The parameter still cuts out the lifted mark on all test schemes by
cancellation of a monomorphism (`equation_restrict`). Its unit on the
overlap is the pullback of the old unit.

In `lift_open`, a map from the étale piece to a scheme factors through a
specified open immersion along the mark. Taking the inverse image of this
open as the new étale piece gives a refinement with the prescribed lift
on the mark and a factorization on the entire new piece.
