# Comparison from the cochain mapping cone to the derived cone triangle

Let `τ : F ⟶ G` be a natural transformation of additive functors between
abelian categories with derived categories. Assume that the source is
Grothendieck abelian. The natural transformation
`Langlands.DerivedCone.derivedConeTriangleUnit τ` maps the localized
mapping-cone triangle of `τ` on any cochain complex `K` to the derived
cone triangle at `Q K`.

The map uses the functorial quasi-isomorphism `K ⟶ I K` into a
K-injective complex from weil-conjectures'
`CochainComplex.toKInjectiveResolution`. It applies the cochain cone
functor to this map and then uses `derivedConeTriangleFac` at `I K`.
The image of the resolution map under `Q` is an isomorphism, so the
result can be read at `Q K`. On a K-injective complex the comparison
agrees with the inverse of `derivedConeTriangleFac`, by naturality of
that factorization at the resolution map.

After identification of the first two vertices of the derived triangle
with `RF(Q K)` and `RG(Q K)`, the two components of the comparison are
the computation units `F.rightDerivedFunctorUnitQ K` and
`G.rightDerivedFunctorUnitQ K`. The component proofs use the known
formulas on `I K` and naturality along the resolution map.
`isIso_derivedConeTriangleUnit_app` uses the two distinguished triangles
to deduce that the comparison is invertible when both computation
units are invertible.
