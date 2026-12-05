# The sheaf of bounded holomorphic functions on a covering

Let `j : X ⟶ R` be a morphism of complex schemes, let `π : T ⟶ X(ℂ)` be a
continuous map, and write `ρ` for the composite `T ⟶ R(ℂ)`. For an analytic open
`V` of `R(ℂ)`, `CoveringFibreFunctions j π V` is the ring of scalar functions on
`ρ⁻¹(V)`, indexed by the fibres of `ρ` over `V`. This indexing realizes
restriction as restriction of a dependent function on `V`.

The subalgebra `boundedCoveringSections j π V` consists of functions with an
extension to `T` satisfying `IsBoundedCoveringFunctionOn j π V`. This predicate
requires holomorphy along the covering and bounds near each point of `V`,
including points outside the image of `ρ`. If two extensions agree on
`ρ⁻¹(V)`, openness gives agreement on a neighbourhood of each point there,
and the bounds use only values on `ρ⁻¹(V)`. The predicate is therefore
independent of the choice of extension. Pointwise sums and products preserve
the bounds by intersecting the neighbourhoods of the summands or factors.

The same locality shows that functions in the base opens of a cover glue in
`boundedCoveringSheaf j π`. At a point of `V`, a bound from an open in the
cover gives a bound over the intersection of its witnessing neighbourhood
with that open. `boundedCoveringSheafScalar` gives the map from the scalar
holomorphic sheaf. A scalar section pulls back to a holomorphic function
along `π` by pullback along `j`, and it is locally bounded by continuity on
the base.

The construction uses the local predicate `IsBoundedCoveringFunctionOn` from
`NormalCrossingsBoundedExtension`. It applies to the morphism and continuous
map in the definitions.

In *SGA 1*, Exposé XII, Théorème 5.1, proof part 2(c), printed page 253, local
Kummer quotients give a finite normal analytic extension. Corollaire 4.6
algebraizes that extension. The relation with bounded functions comes from
pulling back to the punctured regular Kummer model. A locally bounded
holomorphic germ extends across the coordinate hyperplanes by removable
singularities. The extension is invariant under the quotient group by
uniqueness, so it descends. Conversely, properness of the finite analytic
extension gives a uniform local bound for a holomorphic section near the
whole fibre, after shrinking the base neighbourhood.
