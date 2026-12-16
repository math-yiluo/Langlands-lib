# From a translated block shift to a marked interval move

`joinedBlockEntry` is the grouped entry on a shorter chart with the
coefficients replaced by their transverse residues. It includes both the
contour factor \(2\pi\) and the change of measure
\(\sqrt{m_jm_h/(m_j+m_h)}\). `joinedBlockEntry_eq` shows that two charts
for the same crossing give the same result, by expressing both in the
original hyperplane coordinates.

`isIntervalMove_of_isolated` connects `blockEntryAt_shift_of_isolated` to
the marked sums of `IsIntervalMove`. Each isolated crossing involves an
interval different from the moving one and with the same label, by the
orientation and label conditions on `SingletonMove` and the local strip.
Separation modulo half-integers of the stationary centres gives distinct
crossing times for positive speed. The theorem assumes the regular and
isolated strip estimates, interior times, and a bijection of the crossings
with the positions of this label in the tail list.

It also assumes the identifications of the marked entries. Insertions give
the lower wall and lengthenings give `joinedBlockEntry` on a choice of
crossing chart. The shift formula and a finite change of index now give the
required sum. `isIntervalMove_of_separated` allows the latter identification
to be proved just for shorter charts with inherited datum labels and centres
separated modulo half-integers. The existence of these charts follows from
`HasIsolatedBlockCrossing.exists_chart`.

These are sufficient conditions for the local move in the descent of
Mœglin–Waldspurger (1989), §III.6, pp. 660–663. The identifications of the
marked entries for the intertwining operators are separate analytic inputs.
