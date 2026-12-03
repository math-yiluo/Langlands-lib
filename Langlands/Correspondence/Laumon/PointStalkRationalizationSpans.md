# Spanning of the rational stalk by the integral stalk

For a finite coefficient extension `L`, suppose the comparisons for
`𝒪_L ⟶ L` and `L ⟶ ℚ̄_ℓ` of three complexes on the strict special fibre
are isomorphisms. At a separably closed point,
`coefficientChangeStalkSpans_of_isIso` shows that the composite map from
integral stalk cohomology has spanning image in rational stalk cohomology.
The map is the composite of the two maps from `PointStalkCoefficientChange`.

The abelian input is `PointSectionsExtendScalarsStatement`. Its isomorphism
identifies scalar extension of the sections of any integral module on the
point with sections of its scalar extension. `pointModExtendScalars_mapGenerates`
uses this to write the rational sections as sums of composites of maps
from the unit and scalar extensions of integral sections. This uses the
pure tensor formula of the section comparison in weil-conjectures.

For derived complexes on the point, flatness of the two scalar changes
commutes them with cohomology. The two source isomorphisms between shifted
units and the two target isomorphisms of stalk complexes compose. In the
morphism description of stalk cohomology the resulting comparison sends
`v` to `ε ≫ T(v) ≫ d`, with `T` the composite derived scalar change.
The bijections on morphisms from the shifted units given by
`homologyFunctor_map_bijective_pointUnit` lift the abelian spanning sums to
derived morphisms by `exists_eq_sum_comp_map_of_mapGenerates_of_iso`.
The coefficient endomorphisms of the rational shifted unit are scalar by
`exists_eq_pointUnitScalar`. Through `pointSectionsHomEquiv_smul` the derived
sum is therefore a finite linear combination of images. The final conversion
to a finite set combines coefficients of repeated integral generators.
