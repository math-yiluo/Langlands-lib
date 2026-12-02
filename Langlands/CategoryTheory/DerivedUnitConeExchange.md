# Exchange of the cone triangles of adjunction units

Take adjunctions `j ⊣ r` and `j' ⊣ r'`, functors `i` and `i'` with the
same respective sources as `j` and `j'`, and comparisons `t`, `g` and `s`
between the source categories, the targets of the left adjoints, and the
targets of `i` and `i'`. The transformations
`a : i ⋙ s ⟶ t ⋙ i'` and `c : t ⋙ j' ≅ j ⋙ g` induce an exchange of the
whiskered units `i ⟶ (j ⋙ r) ⋙ i` and `i' ⟶ (j' ⋙ r') ⋙ i'`.
Its second component `unitExchangeSnd` uses `a` on `r(j(-))`, the mate
of `c.hom` on `j(-)`, and `r'` of `c.inv`. The unit identity for mates
proves that the two components form a square.

The derived exchange applies `derivedConeTriangleExchange` to this
square in abelian categories with derived categories. The source
categories of `j` and `j'` admit K-injective resolutions. The functor
`t` preserves K-injective complexes. The functors `Lt` and `Ls` agree
with the levelwise functors after localization by isomorphisms `γt`
and `γs`. The functor `Ls` commutes with integer shifts, and `γs.hom`
respects the shift structures on the two composites.

`unitConeExchange_hom₁` identifies the first component with the given
comparison `La : Li ⋙ Ls ⟶ Lt ⋙ Li'` after the identifications
`unitConeπ₁Iso`. The hypothesis `FstRealization` identifies `La` with
the image of `a` on complexes. The second-vertex computation also
requires K-injective resolutions in the targets of `j` and `j'`, and
preservation of K-injective complexes by `j`, `j'`, `r` and `g`.
`JRealization` identifies the derived comparison `Lc.hom` with the
image of `c.hom` on complexes. `UnitCompat` and `CounitCompat` express
the derived adjunction factorization equations in the homotopy
category.

`mateEquiv_app_Q` computes the mate of `Lc.hom` on K-injective
complexes by transporting the unit and counit formula and comparing
the right derived functors there. The proof of
`derivedUnitExchangeSnd_app_Q` computes the remaining factor by
inverting the `JRealization` comparison and applying naturality of the
right derived comparison at `c.inv`. In `unitConeExchange_hom₂`
this computation and localization extensionality identify the second
component with `derivedUnitExchangeSnd` after `unitConeπ₂Iso`.

The construction specializes `DerivedConeExchange` to the whiskered
units of `DerivedUnitCone`. Its comparison formulas follow from
Mathlib's mate and derived adjunction identities.
