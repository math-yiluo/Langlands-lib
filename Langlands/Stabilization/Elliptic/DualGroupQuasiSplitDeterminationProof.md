# Determination of a quasi-split group by its dual group and outer action

`Langlands.Stabilization.Elliptic.dualGroupQuasiSplitDetermination` proves
`Langlands.Stabilization.Elliptic.DualGroupQuasiSplitDeterminationStatement`.
Let `G` and `G'` be quasi-split groups over a number field `F` with dual models
whose matrix L-groups have the same dual group `D`. Suppose that on a dense
subset `Ξ` of the absolute Galois group the actions on `D` agree up to inner
automorphisms. The conclusion is `Nonempty (G ≅ G')` over `F`.

The proof uses the based root datum description of the quasi-split form in
Borel, *Automorphic L-functions*, §2, as explained on the statement page. It
adapts the construction in `DualRealization.exists_torusRealization` to a
comparison of actions on the common kernel. The matrix L-groups themselves
need not be identified by conjugation.

## Matching actions on the kernel

`DualRealization.exists_matching_lift` is a group calculation. Suppose `U`
and `V` are subgroups of `B × Δ` with common kernel `D` for the projection
to `Δ`. Let `a` and `b` be the first coordinates of lifts of `τ` to `U` and
`V`, respectively. Assume that the actions of `a` and `b h` by conjugation
on `D` agree for some `h ∈ D`. Given any other lift with first coordinate `g`
in the first group, `g a⁻¹ ∈ D`. Thus `u = (g a⁻¹)(b h)` gives a lift in the
second group, and its conjugation on `D` agrees with that of `g`.

`DualRealization.exists_weyl_comp_of_outer` applies this calculation at
`τ = σ⁻¹`. Each dual model supplies a matrix normalizing its embedded torus
over `τ`, say `g` and `g'`. Replace `g` by the matching lift `u`. This
preserves the action on the first embedded torus, which lies in `D`. For
the matrix `A ∈ D` comparing the two torus embeddings, `A u A⁻¹` and `g'`
are now lifts in the same group. Their quotient belongs to `D`, so
`exists_weyl_comp_of_normalizing` compares the Galois actions at `σ` up to
a Weyl group element of the second root datum.

## Passing from the dense set to the group isomorphism

The main proof chooses pinnings with Galois-stable bases using
`exists_basedPinning`. Conjugacy of maximal matrix tori in `D` gives a
conjugating matrix `y ∈ D` and an isomorphism of the geometric cocharacter
lattices. `exists_rootPairingEquiv_of_conj` reconstructs the root datum
equivalence. `exists_weyl_comp_based` corrects it by a Weyl element to
preserve the bases, and `exists_dual_comp_weyl` realizes the correction by
a matrix `v ∈ D`. The matrix used in the preceding comparison is `A = v y`.
Since the equivalence and both Galois actions preserve the bases,
`comp_eq_comp_of_weyl` removes the Weyl ambiguity. This gives equivariance
for all `σ` with `σ⁻¹ ∈ Ξ`.

`DualRealization.equivariant_of_dense` extends this equality one character
at a time. Fix `σ` and a character `χ`. The sets where the Galois action on
`χ` and on its image under the equivalence take their respective values at
`σ` are open by `characterLattice.isOpen_setOf_galoisRepresentation_eq`.
The inverse image of their intersection under inversion contains `σ⁻¹`,
so it meets `Ξ`. Equivariance at the inverse of such a point of `Ξ`
gives the equality at `σ` on `χ`. The weight map determines the whole
equivalence by `StarActionIndependence.equiv_ext_of_weightMap`.

Finally `GroupScheme.quasiSplitPinnedRealization` realizes the resulting
based Galois-equivariant root datum equivalence by an isomorphism over `F`.
