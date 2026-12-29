# Realization of an unramified Levi face over the ring of integers

`Langlands.Endoscopy.Weighted.localFaceModelStatement_holds` proves
`LocalFaceModelStatement π p` for every nonarchimedean local field of prime
characteristic `p` and finite unramified quotient `π`. The statement isolates
the geometric comparison used for ordinary terms in Halleck-Dubé, Lemma 16.14,
equation (16.2.2).

Let `C` and `C'` be integral `LocalLevi` data for `π`. Suppose an equivariant
isomorphism `d` of character lattices identifies the roots of the second ambient
group with the roots of the first vanishing on `ν`, preserving the pairings
with the corresponding coroots. Then the given second ambient model embeds as a
closed subgroup of the first. On the generic fibre this subgroup represents
the centralizer of `ν`. The torus isomorphism from the first Levi torus to the
second is compatible with the embedding and pulls back geometric weights by `d`.

## Proof

The theorem applies `localFaceModel_of_reductiveModelTorusIso` from
`LocalFaceModelReduction` to `IntegralModel.reductiveModelTorusIso`.
The point of the comparison is that the two integral models were chosen
independently.

First `LocalLevi.exists_genericFace` in `LocalFaceModelGeneric` realizes the
root data by a generic embedding `j` and a torus isomorphism with the prescribed
pullback. Extending `ν` through the first integral torus gives an integral
centralizer `Z`. Its generic fibre is identified with `C'.G` by `j`.

The integral tori in `C'.B` and `Z` now agree on the generic fibre under the
specified torus identification. The comparison theorem gives an isomorphism
`C'.B ≅ Z` whose generic fibre may be a nontrivial automorphism of `C'.G`,
but which fixes the included generic torus pointwise in these coordinates.
Composing with the closed inclusion of `Z` therefore preserves both the
centralizer property and the prescribed pullback of weights.
