# The shifted unit on a separably closed point

`derivedUpperStarSingleRegularIso` identifies the derived pullback of a
regular module in degree zero with the regular module in degree zero on
the source. It uses flatness of the regular module and the abelian
pullback comparison for the unit. The theorem
`derivedUpperStarSingleRegularIso_inv_comp_map` proves compatibility with
constant scalar endomorphisms by naturality on flat objects and the corresponding
abelian identity. Commuting the pullback with shifts gives
`pointUnitShiftIso` and its scalar identity for the structure map
`π : Spec F ⟶ Spec ℤ`.

On a separably closed field `F`, every endomorphism of `Lπ*(Λ[-n])` is
`pointUnitScalar n s` for a constant scalar `s ∈ Γ Λ`. The proof of
`exists_eq_pointUnitScalar` conjugates by `pointUnitShiftIso` and uses
full faithfulness of the shift and of the derived single functor to find
an abelian regular-module endomorphism. The point functor for modules
is fully faithful at a separably closed point in weil-conjectures.
`bijective_regularEndRingHom_comp_mapFunctor` then identifies this
endomorphism with a scalar from the condensed ring. The scalar identity
for `pointUnitShiftIso` transports it back.

The regular module at a separably closed point is projective by
weil-conjectures' `SepClosedProjective`. Thus `Hⁿ` is bijective on
the morphisms out of `Lπ*(Λ[-n])` by `ProjectiveSingleHomology`.
`homologyPointUnitIso` identifies the cohomology of this source with the
regular module using the shift and degree-zero single-functor comparisons.
