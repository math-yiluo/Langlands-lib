# Bounded central origins and the choice of centre

In the proof of Lemma 2.1 of Arthur, *A stable trace formula III*, §2,
pp. 16–18, the central terms involve translates by rational central
elements bounded outside the set of places. The coefficient action and
the arithmetic description of the semisimple part may present the centre
by different group schemes. This module derives the representative
condition `Descent.BoundedOrigins` in the centre used for the action.

## Comparing representatives

`Centre.onPoints_eq_of_eq` compares two central points whose images agree
in a single component. Pull back to the algebraic closure, use the same
frame to carry both images to each other component and cancel the
epimorphism given by the faithfully flat field extension.

`GlobalCentre.exists_bounded_eq` first uses representability of the
centre in one global component to obtain a point of the second centre.
After localization the two points agree in the image of that component.
Applying the preceding result locally gives equality in every local
component, including those outside the image of the global index map.
The new point therefore satisfies the same boundedness conditions.

`Descent.CentralOrigin.mem` applies this comparison to the centre of a
bounded rational origin. The equality `quotientAt_eq` identifies the
projection of its tuple with the localization used in `CentralOrigin`.
Since the set of places contains the infinite places,
`projectClass_eq_quotientClass_iff` converts the resulting equality of
quotient classes to membership in the required semisimple class.

## Applying the result to the coefficient system

Assume each auxiliary transfer in the resolved system preserves bounded
global parts. Then `Descent.boundedParts` supplies boundedness for every
extended elliptic invariant label. For a central quotient class the
additional hypothesis `RealizesCentralParts` supplies a bounded rational
origin of the semisimple class of that label. Its membership just proved
gives `RealizesCentralParts.origins` for any specified global centre.

`RationalQuotientInputs` requires this lifting hypothesis and
`NoncentralComparison` for the same quotient presentation. The latter
includes the invariant coefficient equality and the stable vanishing
outside the ordinary elliptic range on the indicated admissible
noncentral labels. Both remain hypotheses. `RationalCaseInputs` collects
these data with preservation of bounded parts, the character condition,
regular normalization and basis in the quasisplit case, and matching for
proper transfers. Given these inputs throughout the system,
`rationalCaseInputs` constructs `CaseInputs` for the centres selected by
any `CentralActions` on that system.
