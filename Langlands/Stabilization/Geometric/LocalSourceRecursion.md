# Support of the modified rows on the source Levi

In §3 of Arthur, *A stable trace formula III. Proof of the main theorems*,
pp. 32–33 and 37–38, the partition of unity uses bounded support for the
modified integrals. This module derives support implications for the
ordinary, stable and endoscopic forms from the triangular recursion and
the matching of supports. The conclusion `SupportedOnCompact M supp F`
means that for each test, a nonzero value at $i$ requires the locus
`supp i` to meet the saturation of a compact set under the action of $M$.
The action can be central translation and the locus can specify both the
semisimple class and the height on the Levi.

## From weighted orbital integrals to modified forms

`CompactLifts` is a geometric hypothesis on the parameter map $p$.
For any compact set of parameters there is one compact set whose
saturation meets each corresponding locus. In `CompactLifts.weighted`,
the weighted integral on a centrally translated conjugacy class is
normalized by the given scalar and uses the specified quotient measure.
The parameter map on the ambient group is continuous and invariant under
central translations and conjugation. `ClassSupport.of_weighted_orbits`
bounds the Levi parameters by proper pullback of the ambient bound.
`CompactLifts.supported` then applies the lifting hypothesis to this set.

`CompactRows` records the triangular recursion and support of its original
weighted rows. `CompactRows.ordinary` applies `CompactSystem.support` to
deduce support of each modified integral on the orbital quotient, then
pulls back along the supplied map on tests. `CompactRows.principal`
additionally uses `StableSystem.stableSupport` to treat the stable
subtraction on the ordinary image of a test. `CompactRows.individual`
uses `EndoscopicFamily.compactIntegralSupport` to sum the stable rows
after ambient transfer at a fixed Levi datum. These are applications
of the compact recursion and stable subtraction in the formalization of
Moeglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
VIII.1.9 and VIII.3.9.

## Transfer back to the source

`endoscopic_support` assumes a presentation of each source distribution
by a family of transfers and the evaluation identity `Computes`. Only
the supports of the chosen arguments occur. For each datum take a
compact set controlling its contribution and transport that bound to the
source. The union over the finite family is compact. If the source locus
misses its saturation, every summand vanishes. `CompactLifts.matching`
proves the required transport condition when the auxiliary loci have
the prescribed source parameters under an invariant continuous map.
This proof requires a compact set meeting the source loci up to the
action. It makes no compactness assertion about whole conjugacy classes.
