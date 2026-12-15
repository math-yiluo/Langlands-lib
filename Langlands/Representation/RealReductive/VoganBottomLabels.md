# Recovering refined labels from compact bottom maps

`VoganThetaParabolic.HasCompactBottom` says that a compact type $\tau$ contains a nonzero map from the determinant twist of a compact Levi type $\mu$ into the subspace killed by the compact nilradical. This is the irreducible-target version of the two conditions in `compactBottom`. Postcomposition transports this property across equivalences of compact pair modules.

`VoganCharacterData.refined_of_compactBottom` starts with an inducing principal series decomposition, standard inductions of the whole module and its pieces, and an ambient pair module direct sum with the same indexing. It suffices to verify the following conditions.

* Every inducing piece contains a fine label.
* Each fine label has a one-dimensional space of bottom maps into the ambient standard module.
* If a fine label occurs in an inducing piece, it has a nonzero bottom map into the corresponding ambient piece.
* Two fine labels having the same ambient compact type as a target for bottom maps are equivalent whenever that type occurs in the ambient standard module.

The proof extracts compact retractions onto the individual summands by inverting the sum of the given inclusions and projecting to one coordinate. For each of the finite list of inequivalent fine representatives, the bottom space gives an occurring compact type with a bottom map. Retaining that map allows the last hypothesis to distinguish these types up to equivalence. The one-dimensional calculation in `VoganCompactBottom` gives multiplicity one and transfers occurrence using the retractions. Every fine representative occurs in some inducing piece by `occursIn_inducing`. Conversely, occurrence is preserved on replacing any piece's fine label by its representative. These facts supply all the labels and occurrence data in `refined_of_transfer`, which constructs the required quotient indexing.
