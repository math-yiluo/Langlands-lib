# Vanishing in the two summands of the augmented presentation

`criticalCompanion` uses `CriticalKernelStatement` and `FamilyTracesStatement` to select the place and model at the coordinates of the assembled seed. Apply `FamilyCompanionStatement` to the bounded ordinary expansion and the surjective companion projection. This identifies the forms on all companion tests and gives a bounded character presentation of the augmented side. The formula for its total follows by substituting the sum of weighted traces for the ordinary left side.

Use the transported kernel condition and the probes for this augmented presentation in `FamilyPlaceStatement`. This gives the ready expansion. Assuming the stated identity, the vanishing conclusion applies to both summands of the presentation index. An index on the right would have coefficient $1/4$. An index on the left would have strictly positive coefficient by finite multiplicity. Thus the negative summand index is empty, and each simple fibre is empty.

Finally `CompanionTraceStatement` expresses one eighth of the difference of the two traces on any companion test as a sum over the empty index. Its value is zero. Cancelling the nonzero prefactor and using the two identifications gives equality of the forms.
