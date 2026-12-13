# Regular trace representatives for connected limits

Let the linear real reductive group be connected and let the Hilbert realization of a limit of discrete series be irreducible. A compact Cartan forces the zero group to be the full group. `ambientHaar` carries the given Haar measure across that equivalence.

The manifold and linear regular loci agree. Indeed the generalized fixed dimension at a regular element is the least possible trailing degree of the shifted adjoint characteristic polynomial. Connectedness means that the minimum in the linear Weyl discriminant uses the entire group. The coefficient at that minimum therefore recovers the discriminant at every element.

`exists_smoothRepresentative` applies regular-locus smoothness of invariant eigendistributions to the trace from `ConnectedLimitEigendistribution`. Pulling tests and integrals through the full slice equivalence gives `localTrace_of_smoothRepresentative`. In particular one may use the same function for all regular Cartan slices.

`regularCharacter_of_splitLocalHaar` assumes a locally integrable trace representative near each element where the kernel and image of the adjoint difference are complementary. Each conjugacy class has such a point in its closure. Conjugating a neighborhood back gives local representation near each element. The extension theorem in `HarishChandraLocalHaarRepresentative` identifies these densities almost everywhere with the smooth representative since the regular locus is open and conull. Compact support gives integrability against each test, and transport back to the zero group yields the full trace identity. The hypothesis at singular points remains necessary for this argument.

For the distinction between the character distribution and its regular representative see A. W. Knapp, *Representation Theory of Semisimple Groups* (1986), §X.1, printed pp. 333–334. The comparison and transport arguments here relate the two Library formulations.
