# Right mates of exchanges of triangles

`triangleExchangeRight` takes the mate of a natural transformation
`Ls(T₂ K) ⟶ T₁(L K)` using `L ⊣ R` and the adjunction on triangle categories
induced by `Ls ⊣ Rs`. This gives a natural transformation
`T₂(R K) ⟶ Rs(T₁ K)` between triangle functors.

The three vertex equations follow by projecting the unit, the morphism of triangles,
and the image of the counit in the component formula for a mate. This is the
categorical operation underlying the passage from pullback exchange to pushforward
exchange of specialization triangles.

`mateEquiv_app_conj` gives the component formula after identifying the outside
functors. Naturality moves the source identification across the unit and the
target identification across the counit.
