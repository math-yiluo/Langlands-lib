# Ordered cycles in a proper tempered presentation

This is a reduction of the inducing comparison in AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix D.2, pp. 181–182. The normalization in
§1.10, pp. 29–31 tests the extension by a twisted character identity.
Lemma 6.3.1, pp. 106–107, checks a maximal parabolic comparison by
separating the factors. `TemperedCyclesStatement` combines that method
with the cycle decomposition in `CoTempered.OrderedCycles` for the
special case of the Library's `PacketTable.Presentation`. Every GL
label in such a presentation is self-dual in the block catalogue.

Use a common field model and a nonempty list of GL factors. Both the
ambient and residual keys must present their block multisets. The two
packet hypotheses concern smaller tempered keys only. ECR1 is available
at each such key over the fixed extension. ECR2 is required for that
range with group index equal to the residual index. The conclusion
includes strict descent, temperedness and ECR2 at the residual key.
A nonzero cycle flip uses ECR1 at a principal image of its initial
block. The ordinary cycle needs only transport of an ordinary character.

`OrderedLifts.Realization` supplies unpaired operator data, generator
conjugations with centralizing defects, ordered cuts, rational charts
and `OrderedExtension.Normalized`. In particular the hypothesis includes
the defining full matching identity for the **given** extension, the
comparison of orbital integrals with the product coordinates and the
single-factor charts, including compatibility on the standard projection
in the twisted case. Existence of those data and triviality of the point
group at the split zero endpoint are inputs. No equality of the given
Levi extension with the tensor operator is assumed.

Suppose the standard sources are irreducible and have the indicated
Whittaker data, with tempered matrix coordinates on the quotient models.
For twists with the prescribed group automorphisms, descent from the
standard operators is equivalent to fixing every indicated GL functional.
There is such a descent. The conclusion gives the signed action for all
words and the residual geometry. For **each** normalized twist, Weyl word,
component and shift it gives `OrderedLevi.Orbital` for the original Levi
factors and cuts. The shift is arbitrary in this conclusion. Subsequent
use in the residual comparison requires a compatible choice of shift.
