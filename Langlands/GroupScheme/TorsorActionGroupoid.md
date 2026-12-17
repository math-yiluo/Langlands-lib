# The action groupoid and the geometric points of a quotient

For a flat locally finitely presented group scheme `G` acting on `Z` over
`S`, `QuotientObject.Sections G Z` is Mathlib's `ActionCategory` for the
action of the group of sections of `G` on the sections of `Z`. The
comparison functor `fromAction` takes a section to its orbit pair in the
groupoid of scheme torsors with equivariant map.

These constructions come from `QuotientObject.orbitHomEquiv` in
`TorsorQuotientChart`. With left actions, a scalar `a` carrying `x`
to `y` determines the equivariant map from the orbit of `x` to the orbit
of `y` given by right translation by `a⁻¹`. Indeed the image of that
inverse under the orbit map of `y` is `x`. `orbitArrows` inverts this
construction using the unit section. `orbitArrows_apply` gives the
formula on all test schemes. For successive scalars `a` and `b`, the
composite translates by `a⁻¹ b⁻¹ = (b a)⁻¹`, as required for the
composition law of the action groupoid.

`fromActionFullyFaithful` follows from this equivalence on arrows.
`mem_essImage_iff` says precisely that the underlying torsor admits a
section. An isomorphism from an orbit pair gives the section, and a
section gives an isomorphism from the orbit of its image in `Z`.

`geometric_section` proves that a torsor over an algebraically closed
field has a section. Its scheme is nonempty by surjectivity, and is
Jacobson since it is locally of finite type over the field. A closed
point therefore exists, and Mathlib's `pointOfClosedPoint` gives the
section. Thus `geometricEquivalence` is an equivalence of groupoids.
For any geometric point of `S`, `geometricFiberEquivalence` applies the
same result to the base changed group and target and uses `ULiftHom.equiv`
to obtain the actual fibre of the quotient pseudofunctor. The comparison
keeps all arrows and requires no smoothness or affineness hypothesis.
