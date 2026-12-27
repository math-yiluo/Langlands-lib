# Descent data for a matching family of rigidified torsors

Consider the passage to classes in the presence of a rigidification as in
Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §4.5.6.
`MarkedTests.Thin` is the condition that between any two framed torsors
on any test there is at most one framed arrow. This yields the following
descent constructions directly by uniqueness.

For any family of arrows to a common test, `Matching` gives a framed object
on each member and existence of a framed arrow between the restrictions for
every pair of maps to two members with equal composite. `Matching.data`
chooses such arrows and builds a descent datum for the **underlying** torsors.
For the three descent equations, both candidate arrows preserve the frames,
using `preserves_pullHom` for further restriction and composition for the
cocycle. They agree because `unique` turns both into arrows of the thin
framed groupoid. The overlap arrows retain the chosen frames by
`Matching.preserves_data`.

For two global framed objects, the canonical transition maps of each underlying
descent datum preserve the local frames by the two pullback comparisons.
Consequently arbitrary local framed arrows between the restrictions form a
morphism of these descent data, again by uniqueness. Assuming fullness of the
underlying descent functor, `exists_map` produces an underlying global arrow
preserving the frames after restriction to every member. The family here need
not be covering, so this last assertion is local on the given family.
