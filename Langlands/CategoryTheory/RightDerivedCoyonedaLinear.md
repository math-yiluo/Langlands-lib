# Scalars on right derived sections represented by an object

Let `P` be an object of a Grothendieck abelian category and let a commutative ring `R`
act through `c : R →+* (End P)ᵐᵒᵖ`. Write `G` for `coyonedaSections c`, the functor
of morphisms out of `P` with this scalar structure. The module gives a natural
additive identification `Hom(P[0], Y[n]) ≃+ Hⁿ(RG(Y))`. For each `a : R` with
`c a` central, the identification sends precomposition by `(c a)[0]` to
multiplication by `a`.

For the natural identification, `nonempty_rightDerivedCoyonedaSectionsIso`
uses `derived_coyoneda_evaluation` from weil-conjectures. Forgetting the
`R`-action identifies `G` with additive coyoneda of `P`. Exactness of the
forgetful functor allows it to pass through the right derived functor and
cohomology. The chosen isomorphism gives `rightDerivedCoyonedaSectionsAddEquiv`
objectwise and its naturality is evaluated at each morphism from `P[0]`.

For the scalar calculation, `homology_rightDerivedFunctor_map_shift_single`
first works at `P[0][-n]`. The shift comparison for `RG` and degree-zero
cohomology of `RG` on objects in degree zero identify `Hⁿ(RG(P[0][-n]))`
with `G(P)`. At `G(P)`, postcomposition by `c a` agrees with precomposition
by centrality. `map_eq_smul_id_of_iso` transfers this scalar identity along
the natural isomorphism. For general `Y`, the shift equivalence represents
a map `P[0] ⟶ Y[n]` by a map `P[0][-n] ⟶ Y`. Naturality twice, for the shifted
endomorphism and then for this map, proves `rightDerivedCoyonedaSectionsAddEquiv_smul`.
