# Negation stability of the relative roots of any split torus

`Langlands.GroupScheme.SplitTorusRootNegationStatement` is a proposition; this module states it
and does not prove it.

For every field `k : Type u`, connected reductive group scheme `G` over `Spec k`, split torus
`T` (`IsSplitTorus T.toGrp`) and homomorphism `i : T.toGrp ⟶ G`, it asserts

`∀ α ∈ relativeRoots i, -α ∈ relativeRoots i`.

The relative roots are the published actual Lie weights of `T` through `i`: the nonzero
characters of `T` whose weight space in `Lie(G)` is nonzero. Unlike
`RelativeRootNegationStatement` (module `Langlands.GroupScheme.Rational.RelativeRootNegationStatement`),
the homomorphism `i` need not be a monomorphism and its image need not be a maximal split torus:
`T` may be, for instance, the torus of a root realization mapping to `G` with a finite kernel.

## Mathematical content and provenance

This is a derived statement. The image of `i` is a split subtorus of `G` and lies in a maximal
split torus `S` of `G`; the weights of `T` on `Lie(G)` are the restrictions along `T → S` of the
weights of `S`, so the relative roots of `T` are the nonzero restrictions of the relative roots
of `S`. The relative roots of a maximal split torus of a connected reductive group over an
arbitrary field form a root system (Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
source `kaletha-prasad-2023-bruhat-tits-new-approach`, §2.6(b)), hence are stable under
negation, and negation commutes with restriction.

The statement is used in the combinatorics of the faces of the chambers of a root realization
(Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), source
`waldspurger-2009-twisted-weighted-fl`, §4.4): a realized root that is negative on the vector of
a face has its negative among the roots, so the union of the face with a chamber of its Levi
subgroup is a chamber of the whole root set.
