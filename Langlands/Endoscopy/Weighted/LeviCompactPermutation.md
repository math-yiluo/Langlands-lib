# Compact conjugation on the refined covering classes

The compact character in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.4, p. 155, acts on the rational orbits of a stable Lie
class. This module derives its action on the refined group coefficients
from the covering Levi factor comparison and the pinned integral torus.
The group coefficient already includes the refining weight. The compact
character describes its change when the rational orbit changes.

`CoveringLevi.PinnedLieTarget.multiplier` uses the integral torus of the
ambient group with the given covering Levi. `permutes` lifts an integral
point in the torus coordinates, applies `classPermutation` after scalar
extension and identifies the resulting rational orbit through the ambient
differential. `factor_permutation` and the character calculation give the
change of the Lie factor.

`CoveringLevi.PinnedAlignment.coefficient` uses the inverse of the given
bijection from refined indices. Its value in `coefficient_eq` follows by
using the Levi itself as a face in the factor expansion. `normalized` gives
the scalar-free comparison at each integral point under the common root,
pinning, unit and Frobenius hypotheses.

For a `ShiftedMatch` at one twist, the transported matched point proves
membership in the stable class. `Presentation.lift` supplies a preimage of
every rational point there, and separation follows from the original
refinement. These facts give `representatives`. The support formula then
gives nonvanishing, so agreement at any one representative determines the
scalar. `nontrivial` restricts a detecting absolute inertia element to the
finite splitting field and applies `leviCoverTorusCharacter_ne_one` under
the first root condition. `ShiftedMatch.permutes` shows that the same
permutation multiplies all twists' coefficients by the compact character.
The measure comparison is separate from this permutation of classes.
