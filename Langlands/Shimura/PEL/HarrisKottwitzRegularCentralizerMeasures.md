# Transporting centralizer measures for regular Harris classes

For regular rational similitudes in the division algebra, the commutant of
the underlying unit consists of linear combinations of its powers.
`regularCentralizer_mul_comm` uses this description to prove commutativity.
`isRegularRational_of_geometricConjugacy` uses a rational algebra conjugator
and invariance of the reduced characteristic polynomial under unit
conjugation. In `nonempty_regularCentralizerTransport`, commutativity makes
the hermitian twist by the conjugator's Gram unit trivial on the
centralizer. The rational algebra conjugator therefore intertwines the
restricted involutions.

`exists_regularGeometricOrbitalData` transports the product Haar measure
from the reference torus to the adelic centralizer at a rational lift.
The lift's rational centralizer is discrete and cocompact, which gives
right invariance of its Haar measure. The orbital quotient measure comes
from `compatibleMeasureExists`. The isomorphism of rational subgroups
allows `isCompatible_map_count` to transport the counting-normalized
rational quotient measure as well.

`exists_geometricSide_of_regularCentralizerMeasures` applies this
construction at each regular representative of a geometric family. It
retains the original representatives and their covering property, and
uses the original measures at the other representatives.

The measure construction implements the common centralizer normalizations
used to compare the geometric sum and the regular triple sum in
Kottwitz, *On the \(\lambda\)-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), §§4–5.
