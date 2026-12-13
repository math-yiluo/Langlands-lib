# Smooth extension of the invariant integral in split rank at most one

`invariantIntegralExtensionRankOne` proves `InvariantIntegralExtensionRankOneStatement` by
applying `invariantIntegralExtensionRankOneReduction` to the [orbital and compact
Cartan estimates](InvariantIntegralAnalyticInputs.md), continuity of the constant term,
the Levi formula and the [jump relation](InvariantIntegralWallJump.md).

The first five inputs yield regularity away from the noncompact imaginary walls.
At a wall the Cayley transform raises the split rank by one. The hypothesis on higher
split rank makes zero an extension of the transformed invariant integral there.
Every derivative of that extension vanishes, so the jump relation identifies the two
one-sided limits for every word. The wall extension theorem glues the derivatives
and preserves the Schwartz bounds and the compact support conclusion.

See Knapp, *Representation Theory of Semisimple Groups* (1986), §XI.4, p. 402,
and §XI.6, pp. 407–410, and Bouaziz, *Intégrales orbitales sur les groupes de Lie
réductifs* (1994), condition I3 on p. 580 and Théorème 3.3.1 on p. 582.
