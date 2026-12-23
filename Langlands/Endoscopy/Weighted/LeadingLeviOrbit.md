# Stabilizers and normalized orbit measures on face Levis

The orbital integrals in Waldspurger, *Changement de caractéristique et intégrales orbitales pondérées*, §6.9, (14)–(17), use the residual element both in the centralizer and in intermediate Levis. This module obtains the local witnesses for that passage from the given ambient data.

`Inherited.Centralized.regular_y` transports the residual toral coordinates through the closed inclusion of the Levi centralizer. The relation to the original torus identifies the resulting vector by injectivity of the differential. Conjugating back gives regularity for the remaining roots, since their values are nonzero by `LeadingPair.regular`.

For a parabolic with Levi $L$ containing the base Levi $M$, suppose the ambient stabilizer of the Lie element is contained in the image of $M$. Equivariance and injectivity of the differential identify the stabilizer in $L$ with the inverse image of the ambient stabilizer. The factorization through $M$ gives both the corresponding containment in $L$ and surjectivity onto the ambient stabilizer. The closed embedding on rational points makes `Inherited.Parabolic.centralizerEquiv` a topological group isomorphism.

`exists_orbitMeasure` transports the supplied stabilizer measure by the inverse isomorphism. `RationalLie.CompactUnit.map` preserves the mass-one normalization on the largest compact subgroup. Right invariance also transports, and `RationalLie.quotient_exists` gives the quotient measure compatible with the model Haar measure on $L$. Finally `exists_unipotentHaar` supplies a Haar measure on the rational points of the unipotent radical by local compactness. No comparison of these unipotent measures between fields is required here.
