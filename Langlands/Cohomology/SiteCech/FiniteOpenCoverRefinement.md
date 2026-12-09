# Restriction between finite open covers

Let `U` and `V` be open covers of a topological space indexed by the same
finite set, with `U i ≤ V i` for every index `i`. The natural transformation
`finiteOpenCoverCochainsRestriction` maps the Čech cochains of `V` to those
of `U` for sheaves of modules over a commutative ring. Under the product
description of each cochain term,
`finiteOpenCoverCochainTermEquiv_restriction` identifies its component at a
tuple with restriction from the intersection in `V` to the intersection
for the same tuple in `U`.

`FiniteOpenCoverRefinementStatement` says that this cochain map induces an
isomorphism in every degree on a coefficient sheaf that is termwise
acyclic for both covers. Here termwise acyclicity means that all positive
right derived functors of each cochain term vanish on the coefficient
sheaf. `termAcyclic_of_openIntersections` in `FiniteOpenCoverComparison`
provides a sufficient condition in terms of the tuple intersections.

## Proof

The inclusions define a map between the coproducts of representable
presheaves over the terminal representable. Functoriality of the augmented
Čech nerve gives a map of free chains, and precomposition gives the
restriction of cochains. On each tuple, the nerve map followed by a
projection is the inclusion of that intersection into the corresponding
member of `V`. This follows from the wide pullback equations and uniqueness
of morphisms between opens. Naturality of the free representable
correspondence then gives the coordinate formula.

In degree zero the cochain map commutes with the augmentation, whose
target represents global sections for both covers. This identifies the
induced map in degree zero with the identity on global sections. The
general comparison `ComplexDerivedComparison.isIso_homologyMap_of_isIso_zero`
uses dimension shifting. It embeds the coefficient sheaf in an injective,
applies both complexes to the resulting short exact sequence, and compares
their long exact cohomology sequences. The cokernel remains termwise
acyclic for both covers and injective coefficients have vanishing positive
Čech cohomology. Induction proves the isomorphism in all degrees.

## Source

The refinement comparison is used for the two nested finite covers in H.
Cartan, *Un théorème de finitude*, Séminaire Henri Cartan 6 (1953–1954),
exposé 17, §3. The proof here expresses this step using the free Čech
augmentation and dimension shifting. [Numdam edition](https://www.numdam.org/item/SHC_1953-1954__6__A17_0/)
