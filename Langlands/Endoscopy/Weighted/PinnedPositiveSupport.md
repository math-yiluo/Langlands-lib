# Support and ramified cancellation

The regular comparison has two branches, following the vanishing
and descent alternatives of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §§5.3–5.4 and 6.3. They are hypotheses on the
geometric presentation of an argument.

`PinnedRamified` provides the pinned exponential data for the
compact-unit normalization of one group row. It includes a rational
chamber, the two indicated torus conditions and neutral roots on
each surviving twist. The ramified cancellation theorem for the
shifted Levi gives zero on this row. `divided_transfer` and positivity
of the original compact mass then give zero with the original measures.

`PinnedMissOrRamified` asks for these data only if a matching
diagram meets the unit up to conjugacy. Otherwise every regular
presentation belongs to the off-unit span and the transferred sum
vanishes term by term.

For an auxiliary argument `PinnedVanishing` compares the translated
coefficient row with an ordinary transfer, including its central
character, only at heights attained on the unit. In any finite
resolution a nonzero ordinary evaluation forces this height condition.
The coefficient comparison cancels the inverse character, and the
preceding vanishing result applies to the ordinary transfer. This
proof does not require a unique translate or a prescribed height
kernel. It also permits a separate off-unit test at each node.

`PinnedPositiveSupport.identity` uses vanishing of every raw auxiliary
value to obtain vanishing after stable subtraction. In the compact
branch it applies `PinnedPositiveExpansion.identity` with its local
models and both Lie sources. The source conditions are vacuous in
the vanishing branch. The main and auxiliary support hypotheses
are supplied independently.
