# Morphisms of triangles between two functorial cones from exchanges

`Langlands.CategoryTheory.FunctorialConeExchange` builds a morphism of
triangles from an exchange `T ⋙ Ls.mapTriangle ⟶ Lg ⋙ T` of one functor to
triangles with itself. This file does the same for two functors to
triangles in possibly different pretriangulated categories.

Let `T₀ : C₀ ⥤ Triangle D₀` and `T₁ : C₁ ⥤ Triangle D₁` have distinguished
values. Fix identifications of their first two vertices with `F₀`, `G₀`
and `F₁`, `G₁` under which their first arrows are `α₀` and `α₁`. Let
`Ex : T₀ ⋙ Ls.mapTriangle ⟶ Lg ⋙ T₁` be an exchange along `Ls : D₀ ⥤ D₁`
and `Lg : C₀ ⥤ C₁`. For objects `P` of `C₀` and `P'` of `C₁` and a map
`c : Lg.obj P ⟶ P'`, `FunctorialCone.exchangeTriangle₂` is the morphism
from the `Ls` image of the triangle of `P` to the triangle of `P'`. Both
triangles are those of `FunctorialCone.ofTriangleFunctor`. The morphism is
`Ex.app P` followed by `T₁.map c`, conjugated by the comparison isomorphisms
`ofTriangleFunctorTriangleIso`.

`exchangeTriangle₂_hom₁` and `exchangeTriangle₂_hom₂` compute the first two
components. They apply when the components of `Ex` are given under the vertex
identifications by transformations `A : F₀ ⋙ Ls ⟶ Lg ⋙ F₁` and
`B : G₀ ⋙ Ls ⟶ Lg ⋙ G₁`. The components are then `A.app P ≫ F₁.map c` and
`B.app P ≫ G₁.map c`, by naturality of the vertex identifications.
`exchangeTriangle₂_hom₃` gives the third component as the third component of
`Ex.app P` followed by that of `T₁.map c`. The comparison isomorphisms are
identities on third vertices.

`exchangeAct₂` is this map of third vertices for any two functors to
triangles. `exchangeAct₂_comp` is its composition law for three functors
`T₀`, `T₁`, `T₂` to triangles. Its first hypothesis says that the exchange
`E₀₂` along the composite agrees on third vertices with `E₀₁` followed by
`E₁₂`, through transformations `cs : L₀₂ ⟶ L₀₁ ⋙ L₁₂` and
`cg : M₀₂ ⟶ M₀₁ ⋙ M₁₂`. Its second hypothesis says that the maps `c` are
associative. The proof moves the map induced by `c₀₁` past `E₁₂` by
naturality. `exchangeAct₂_naturality` treats a source varying through a
functor `Lp₀ : B ⥤ C₀` and a target varying through `Lp₁ : B ⥤ C₁`, with
`c : Lp₀ ⋙ Lg ⟶ Lp₁`. It follows from naturality of `Ex` and of `c`.
