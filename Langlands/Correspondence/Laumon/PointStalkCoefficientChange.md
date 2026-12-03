# Equivariant change of coefficients on stalk cohomology

For `a : Λ ⟶ Λ'` write `T` for derived extension of scalars on each scheme,
and suppose `c : T C₀ ⟶ C` is a comparison on the strict special fibre.
For a point `x`, `coefficientChangeStalk` is an additive map on cohomology.
In the description by `pointSectionsHomEquiv`, it is the map
`v ↦ ε ≫ T(v) ≫ d_x ≫ Lx*(c)` of `coefficientChangeHom`.
Here `d_x` is the pullback scalar comparison at `C₀`. The source map `ε`
is the isomorphism `pointUnitShiftExtendScalars` from the pulled-back
shifted unit with coefficients `Λ'` to `T` of the one with coefficients `Λ`.

The source isomorphism is obtained on `Spec ℤ` by computing derived
extension of the regular module in degree zero and commuting it with the
shift. Pullback to the point and the comparison along `π` give `ε`.
`specZUnitShiftExtendScalars_comp_map` and
`pointUnitShiftExtendScalars_comp_map` transport multiplication by constants
along these two steps, using `RegularExtendScalarsSmul`. The scalar formula
in `PointStalkHom` then gives semilinearity of `coefficientChangeStalk` along
`Γ(a)`.

Equivariance assumes the coefficient comparison `c` intertwines the maps
on `C₀` and `C` through the pullback scalar comparison at `s_σ`. In
`coefficientChangeHom_transport`, the abstract identity
`Langlands.CategoryTheory.transport_comp_map_comp` compares the two actions
`v ↦ c_π ≫ Lτ*(v) ≫ t`. Its source square follows by composition coherence
for the factorization `Spec τ ≫ π = π`. Its target square follows by applying
composition coherence to `Spec τ ≫ x` and `x ≫ s_σ`, and by naturality
for the equality of these morphisms. The proof uses
`derivedUpperStarExtendScalarsIsoCompCoherence` and
`derivedUpperStarExtendScalarsIso_hom_app_eqToHom` from weil-conjectures.
The description of the stalk action in `PointStalkHom` then transports
this identity to `coefficientChangeStalk_pointStalkAction` on cohomology.
