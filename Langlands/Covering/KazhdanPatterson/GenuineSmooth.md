# Genuine smooth representations

A fixed faithful complex character \(\epsilon\) of the coefficient group specifies the scalar action of every coefficient on every vector. `GenuineSmoothRep` is the full subcategory of `SmoothRep` satisfying this equation, with the usual smooth intertwiners. Injective and surjective intertwiners transfer the scalar equation to subrepresentations and quotients. It therefore holds on their subquotients. A continuous equivalence preserving the coefficient maps gives smooth pullback with the same scalar action. For a trivial coefficient group the scalar condition holds on every smooth representation.

`KPGenuineSmoothRep` and `KPGenuineLeviSmoothRep` use an ambient cocycle extension with its specified topology and the actual subgroup lying over a standard Levi. The coefficient maps are the kernel inclusion and its corestriction to the Levi preimage. Ambient restriction retains the underlying vector space, the linear intertwiners and the fixed coefficient character.

This is the notion of genuine representation in Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, §4, printed p. 1063 (PDF p. 23). Their convention on complex smooth representations is in §2, printed p. 1044 (PDF p. 4). [Kaplan, Lapid and Zou](https://doi.org/10.1090/ert/659)
