# Finite geometric torsors on a pullback square

## Setting

`X`, `Z` and `W` are schemes and `G` a group. `Q : Action X.Etale G` is an étale scheme
`Q.V.hom : Q.V.left ⟶ X` with an action of `G` by automorphisms over `X`. The hypothesis
`hsq : IsPullback w q Q.V.hom f` gives a pullback square

```
W --w--> Q.V.left
|q          | Q.V.hom
Z --f-->    X
```

with `f : Z ⟶ X` arbitrary. `σ : G → (W ⟶ W)` is a family of endomorphisms of `W` with two
hypotheses:

- `hσq : ∀ g, σ g ≫ q = q`: each `σ g` is a morphism over `Z`;
- `hσw : ∀ g, σ g ≫ w = w ≫ (Q.ρ g).asHom.left`: `σ g` lies over the deck transformation of
  `g` on `Q`.

## The action

`etale_of_isPullback_square` states that `q` is étale, as the base change of the étale map
`Q.V.hom` (`MorphismProperty.of_isPullback`).

`pullbackSquareAction Q hsq σ hσq hσw : Action Z.Etale G` is the étale scheme `q` over `Z`,
on which `g` acts by `σ g`. The group laws `σ 1 = 𝟙 W` and `σ (g * g') = σ g' ≫ σ g` are
checked on the two projections of the pullback square (`IsPullback.hom_ext`). After
composition with `w` they become the group laws of `Q`, by `hσw`. After composition with `q`
both sides are `q`, by `hσq`. The simp lemmas `pullbackSquareAction_V_left`,
`pullbackSquareAction_V_hom` and `pullbackSquareAction_ρ_left` record that the total scheme
is `W`, the structure map is `q` and `g` acts by `σ g`; all hold by definition.

## The torsor property

`pullbackSquareAction_isFiniteGeometricTorsor` takes `hQ : IsFiniteGeometricTorsor X Q` and
concludes that `pullbackSquareAction Q hsq σ hσq hσw` is a finite geometric `G`-torsor over
`Z`. Each part of `IsFiniteGeometricTorsor` is checked in turn.

- `G` is finite, as part of `hQ`.
- `q` is finite and surjective, as the base change of the finite surjective map `Q.V.hom`.
- Simple transitivity on geometric fibres: let `Ω` be a separably closed field and
  `a b : Spec Ω ⟶ W` with `a ≫ q = b ≫ q`. Then `a ≫ w` and `b ≫ w` have the same image in
  `X`, by the commutativity of the square. Hence `hQ` gives a unique `g` with
  `(a ≫ w) ≫ (Q.ρ g).asHom.left = b ≫ w`. For every `g'`, `a ≫ σ g' = b` holds exactly
  when `(a ≫ w) ≫ (Q.ρ g').asHom.left = b ≫ w`. One direction composes with `w` and uses
  `hσw`. The other checks both projections of the pullback square, using `hσw`, `hσq` and
  `a ≫ q = b ≫ q`. So the group element given by `hQ` is the unique one for `a` and `b`.

The Library theorem `IsFiniteGeometricTorsor.pullback` is the special case of the chosen
fibre product `pullback Q.V.hom f`. Here the square is arbitrary. This matters when the
pulled-back scheme already has a given description, such as the geometric special fibre of a
model.
