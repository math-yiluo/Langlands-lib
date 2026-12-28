# Global kernel pairs and their restrictions

This module specializes the two gluing lemmas of [KernelGluingGlobal](KernelGluingGlobal.md) to the kernel action of $J$ on $H$ through $j$ on the family over $\operatorname{Spec} A$. The distinguished point is the unit of the pullback of $H$. Affineness of both schemes, flatness and local finite presentation of $J$ persist under base change. The isomorphism over $V$ gives the orbit hypotheses by `isIso_away`, `isIso_at` and `isIso_orbit_of`.

Use `atIso` at a mark $p$ to take the disc model given by `FormalDisc.familyMap` at `markOf S p`. Then `iso_of_restrict` applies `hom_of_restrictions` to the supplied isomorphisms on these discs. Since the global pairs form a groupoid, the resulting arrow gives an isomorphism.

For `exists_restrict`, a tuple of pairs on the prescribed discs gives data at the marks by the same inverse indexing. `exists_of_restrictions` supplies a global pair with these restrictions up to isomorphism. The identity `markOf_mark` changes the resulting assertions back to the original indices. These arguments also apply to an empty set of marked points.
