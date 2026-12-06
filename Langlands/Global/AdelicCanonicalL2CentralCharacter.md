# Central characters of canonical adelic summands

`CanonicalL2CentralCharacter` bundles a continuous character of the centre of
the adelic group with its scalar action on a subspace of the canonical quotient
representation. It also records triviality on the intersection of the centre
with the subgroup defining the quotient.

`nonempty_canonicalL2CentralCharacter` constructs this data for a closed
irreducible subrepresentation. Restrict the bounded right action to the closed
subspace. The restricted operators preserve inner products, so their adjoints
are the operators for the inverse group elements. Hilbert space Schur's lemma
therefore makes every central operator scalar. Its eigenvalue on a fixed
nonzero vector is multiplicative, and a normalized matrix coefficient proves
continuity. A central element of the quotient subgroup acts trivially by
right translation on every coset, so its scalar is one.
