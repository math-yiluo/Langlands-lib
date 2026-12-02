# Actions from exchanges of cone triangles

Suppose `T : C ⥤ Triangle D` has distinguished values and identifications
of its first two vertices under which its first arrow is `α : F ⟶ G`.
Let `Ex : T ⋙ Ls.mapTriangle ⟶ Lg ⋙ T` be an exchange. Given an object `P`
and a map `c : Lg.obj P ⟶ P`, `FunctorialCone.exchangeTriangle` applies
`Ex.app P` followed by `T.map c`, with the source and target expressed
using `FunctorialCone.ofTriangleFunctor`.

The first two component formulas follow from naturality of the vertex
identifications. The isomorphisms comparing the triangles at the source
and target are identities on the third vertices. The third component
therefore equals `exchangeAct T Ex P c`, which composes the third
components of `Ex.app P` and `T.map c`.

`exchange_hom₃_comp` computes the action of a composite from the
composition law of the exchanges and the associativity law for `c`. The
proof uses naturality of the exchange to move the map induced by `c` past
the preceding exchange. `exchangeAct_naturality` applies when `P` varies
through a functor `Lp` and `c` varies through a transformation
`Lp ⋙ Lg ⟶ Lp`. It uses naturality of both transformations.

These are consequences of the triangle comparison in
`Langlands.CategoryTheory.FunctorialConeOfTriangle` and functoriality of
maps of triangles.
