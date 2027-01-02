# The endoscopic datum of a saturated descent component

`DescentSaturatedDatumStatement` combines the equality case in Mœglin
and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.1–2, pp. 375–382, with the indexing of the particular
case in vol. 2, VII.9.7, pp. 931–932.

The expansion, torus, parent pair `p`, datum `D₀` and triple `z₀` are
fixed. The input `Count K p D₀ z₀` records the multiplicity calculation
for that lift. An `Incidence` links a triple `y` of the expansion to
the geometric row for a nonstandard triple `T`. It uses the actual
raw image of the lift in `y`, the family member at its torus index,
and the same dual character `W.s` in both the subsystem and matrix
calculations. The hypotheses include realization of the row, the
pinned lift and the conjugation to torus position. They do not
require that the torus position be a coboundary.

For every positive-cost profile and every valid cycle `D` on its
component, `Components` gives the fit and budget for `D.R`. In the
saturated case, the source marking and dual calculations apply to
this very cycle. Full configuration supplies the orbit coverage for
the dual norms. `Identified` retains the coboundary, the resulting
global equivalence with its conjugating matrix, and the marking of
both pairs. Uniqueness in the refined fibre then gives `y = z₀`.

For `y ≠ z₀` the conclusion excludes saturation on that same reduction.
Existence of profiles and of cycles for the positive costs gives
`DescentMaximal.Nonsaturated` for `T`, with zero-cost profiles needing
no reduction. The profile, cycle, fit, marking and dual statements
are explicit inputs. Identification of a presentation for the maximal
term requires its geometric comparison in addition to this result.
