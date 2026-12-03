# Prime-adic monodromy of an abelian scheme with a model

Let `j : S ⟶ T` be a morphism of schemes, `s` a geometric point of `S`, and
`p` a prime such that every power `p ^ n` is a unit on `S` and on `T`. Let `A`
be an abelian scheme over `S` with an isomorphism `e : A ≅ j^* B` to the base
change of an abelian scheme `B` over `T`.

`rationalMonodromyRepresentation_eq_one_of_model` proves: an element
`σ ∈ π₁(S, s)` whose image under `fundamentalGroupMap j` in `π₁(T, s ≫ j)` is
the identity acts as the identity on the rational `p`-adic Tate module
`V_p(A)` at `s` (the Library's `PrimeAdic.rationalMonodromyRepresentation`,
which takes the finite étaleness of torsion as the hypothesis
`TorsionFiniteEtaleStatement`).

## Proof

For the base change `B' = j^* B`, the Library's comparison
`rationalBaseChange j B` is an injective map from `V_p(B')` at `s` to `V_p(B)`
at `s ≫ j`, and `rationalBaseChange_monodromy` says that it intertwines the
monodromy of `σ` with the monodromy of its image in `π₁(T, s ≫ j)`. That image
is trivial, so `σ` fixes `V_p(B')`. The isomorphism `e` induces mutually
inverse maps between `V_p(A)` and `V_p(B')` (`rationalMap`, with
`rationalMap_comp` and `rationalMap_id`), and these commute with monodromy
(`rationalMonodromy_map`), so `σ` also fixes `V_p(A)`.

## Origin

This is the functoriality of the `p`-adic monodromy representation under base
change: the representation of `π₁(S)` on the Tate module of a base-changed
abelian scheme factors through `π₁(T)`. It is the mechanism behind the
criterion of Néron–Ogg–Shafarevich in the direction "good reduction implies
unramified"; the module states it for a general morphism `j`.
