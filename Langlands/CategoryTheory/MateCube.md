# Right mates of a commutative cube

`mate_cube` is a lemma on mates in the sense of Mathlib's `mateEquiv`. Take two
squares of left adjoints, `p : Φ₂ ⋙ Ls ⟶ L ⋙ Φ₁` and
`p' : Φ₂' ⋙ Ls' ⟶ L' ⋙ Φ₁'`, for adjunctions `L ⊣ R`, `Ls ⊣ Rs`, `L' ⊣ R'` and
`Ls' ⊣ Rs'`. Join them by functors `G₁, G₂, H₁, H₂`, by the squares
`qC : G₂ ⋙ L' ⟶ L ⋙ G₁` and `qD : H₂ ⋙ Ls' ⟶ Ls ⋙ H₁`, by a natural
transformation `γ₁ : Φ₁ ⋙ H₁ ⟶ G₁ ⋙ Φ₁'`, and by a single morphism
`γ₂ : H₂ Φ₂ (R K) ⟶ Φ₂' G₂ (R K)`. Suppose the cube commutes at `R K`. Then the
right mates of `p`, `p'`, `qD` and `qC` form a commutative square at `K`.

Each right mate enters only through the equation of its counit transpose
(the hypotheses `he`, `he'`, `hbd`, `hbc`). So the lemma applies to any
morphisms satisfying these equations, without identifying them with
`mateEquiv`.

The proof transposes the claimed equation along `Ls' ⊣ Rs'`. The naturality of
`qD`, `γ₁` and `p'` and the four counit equations then reduce it to the
commutativity of the cube at `R K`.
