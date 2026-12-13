# Detecting central values through finite quotients

This gives a finite group method for the implication from tempered traces
to orbital integrals in Li, *La formule des traces pour les revêtements de
groupes réductifs connexes II*, Théorème 5.8.10, in the special setting of
central orbits and a group compact modulo its center. The method is derived
from finite character completeness and the definition of the distribution
character.

For a locally constant homomorphism `q` to a group `B`, the linear form
`discreteQuotientPairing μ f q hq` integrates `f(x) u(q(x))` against μ as a
function of `u`. A finite-dimensional representation pulled back along `q`
is admissible because its kernel contains an open subgroup. By expanding the
trace in a basis and applying `Hecke.integratedAction_dual` to each diagonal
coordinate, `distribution_comp_discreteQuotient` identifies its character
distribution at `f` with the pairing against its original character.

Suppose the central quotient of the source is compact and `q` surjects onto
a finite group. An irreducible representation remains irreducible on
pullback. Each central scalar has finite order, so its central character
is unitary. Absolute matrix coefficients on the central quotient are
continuous with compact support, giving temperedness for every Haar measure.
Thus `KPTemperedTraceVanishing.discreteQuotient` obtains vanishing of the
pairing against all class functions by `FiniteRep.CharacterCompleteness.mem_span_character`.

At a central point `z`, the indicator of `{q(z)}` is a class function.
Suppose every nonzero value in its fiber is `f(z)`. If `f(z)` were nonzero,
the intersection of the fiber with the support would be an open set of
positive finite measure. The pairing would equal that measure times `f(z)`,
contradicting vanishing. This proves `KPTemperedTraceVanishing.eq_zero_of_finiteQuotient`.
