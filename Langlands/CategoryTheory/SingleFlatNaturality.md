# Naturality on flat objects in degree zero

For an additive functor `F` preserving K-flat quasi-isomorphisms, the
comparison `F.leftDerivedFunctorSingleFunctorIsoOfFlat` of weil-conjectures
identifies `L(F)(P[0])` with `(F P)[0]` for a flat object `P`. The theorem
`leftDerivedFunctorSingleFunctorIsoOfFlat_hom_naturality` gives the naturality
square for a morphism `t : P ⟶ Q` between two flat objects, under the same
resolution and tensor hypotheses as the comparison.

The proof expands the composite defining this comparison. It uses naturality
of the single-complex comparisons with the quotient functors, of the
left-derived counit, of the comparison through the homotopy category, and
of `HomologicalComplex.singleMapHomologicalComplex`. Composition of these
squares identifies `L(F)` applied to `t[0]` with `(F t)[0]` through the two
flat-object identifications. This gives the square for scalar endomorphisms
of a regular module after it is placed in degree zero.
