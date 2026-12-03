# The stalk product for a derived direct image

In the stationary-phase argument the derived direct image on the special
fibre is evaluated at the strict residue point. The projections of the
resulting product are restrictions to points in the source fibre. This
module identifies the projections by their adjunction counits.
[Laumon (1987), proof of Proposition (2.3.3.1), p. 161](https://www.numdam.org/item/PMIHES_1987__65__131_0.pdf#page=32)

`DerivedPointStalkProductStatement` works for schemes `X`, `Y`, and `P`, a
morphism `c : X ⟶ Y`, an isomorphism `t : P ⟶ Y`, and maps `x i : P ⟶ X`
with `x i ≫ c = t`. Let `B` be a derived complex of condensed-coefficient
pro-étale modules on `X`. Suppose the units `B ⟶ R(x i)_* L(x i)^* B` form
a limit fan. Then `derivedPointStalkFan` is a limit fan with vertex
`Lt^* Rc_* B` and factors `L(x i)^* B`. Its projection at `i` first applies
the inverse-image composition isomorphism induced by `x i ≫ c = t`, then
applies `L(x i)^*` to the counit of `Lc^* ⊣ Rc_*` at `B`.

The proof is categorical. For a test object `H` on `Y`, it transposes a
map `H ⟶ Rc_* B` to `Lc^* H ⟶ B`. The limit property of the unit fan
then gives a family of maps `Lc^* H ⟶ R(x i)_* L(x i)^* B`. Transposing
again and using the pullback composition isomorphism gives a family
of maps `Lt^* H ⟶ L(x i)^* B`. The triangle identity and naturality of
that isomorphism identify this bijection with composition by the stated
projections. Since `Lt^*` is an equivalence, its full faithfulness gives
the universal property at tests `Lt^* H` and its essential surjectivity
extends it to every test object on `P`.
