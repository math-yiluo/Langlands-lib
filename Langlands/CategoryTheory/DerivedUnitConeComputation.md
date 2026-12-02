# Vertex computations for the cone of a whiskered unit

`rightDerivedUnitOnComplexes` collects the computation units
`Q(R K) ⟶ R(R)(Q K)` of an additive functor `R` into a natural
transformation on cochain complexes. Here the abelian source category
admits K-injective resolutions and `R(R)` denotes total right
derivation.

For the whiskered unit `i ⟶ j ⋙ r ⋙ i` of an adjunction `j ⊣ r`, let
`Li` and `Lj` be functors on derived categories identified on the
homotopy categories with `i` and `j` followed by localization.
`nearbyUnitOnComplexes` maps `Q(i r j K)` to `Li(R(r)(Lj(Q K)))`
using the computation unit of `r` at `j K`, between the inverse
levelwise comparisons for `Li` and `Lj`.

Suppose the common source of `i` and `j` is Grothendieck abelian
and `j` preserves K-injective complexes. After identification of the
derived cone's first two vertices by `unitConeπ₁Iso` and
`unitConeπ₂Iso`, the projections of `derivedConeTriangleUnit` are
the inverse levelwise comparison for `Li` and the map
`nearbyUnitOnComplexes`, respectively. The proof uses the formulas
for the vertex isomorphisms on K-injective complexes. Naturality
along the functorial resolution map extends the equations to every
complex because the codomain functors factor through localization.
