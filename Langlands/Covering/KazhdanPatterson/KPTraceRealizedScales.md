# Scales for the finite factors of a realized tensor

Fix a finite place and a component of the trace cover data. In rank at least two,
`KPTraceCoverData.RealizedScalesStatement` assumes `RealizesTensor` and the
local Borel and Haar hypotheses on the centres. It gives positive scales for
the linear and covering factors with the following two quantifier orders.

* One pair of scales works for **every** matching test at the trace place, with
  the fixed measure on the covering centre used in `Matches`.
* For each `IntegralPair` there are scales that also enforce the cuspidality
  requirements in `SelectedAt`. These scales may depend on the pair.

In both cases `ScaledPair` requires the same scales to work after every
admissible removal. The selection after removal does not require cuspidality.

This is a consequence of local matching and the central restrictions in the
tensor realization. The proof `realizedScales` restricts the global linear
central character to local units of the field and uses openness of its kernel.
For the first assertion it applies `exists_factorScales` with the fixed measure
and uses `Removal.matching` for the cut tests. For the second assertion it uses
`selectedRemoval`, allowing the covering measure in the integral pair to vary.

The accompanying `selected_regular` transfers regularity of powers and of
covering projections to the selected factors. A nonzero projected value has
a nonzero summand at a kernel translate, which has the same projection.
