# Morphisms from the projective line to an abelian variety are constant

`Langlands.AbelianScheme.ProjectiveLineAbelianConstantStatement` says that
every morphism of `K`-schemes from the projective line `ℙ¹_K` to an abelian
variety over a field `K` is constant. The module states the proposition and
does not prove it.

## Statement

The universe is `u`. For

- a field `K`;
- an abelian scheme `B` over `Spec K` (the bundle `Langlands.AbelianScheme`
  of the module `Langlands.AbelianScheme.Basic`: a commutative group scheme
  whose structure morphism `B.X.hom : B.X.left ⟶ Spec K` is smooth, proper and
  geometrically connected), that is an abelian variety over `K`;
- a morphism `f : ProjectiveLine (Spec K) ⟶ B.X.left` with
  `f ≫ B.X.hom = ProjectiveLine (Spec K) ↘ Spec K`, that is a morphism
  `ℙ¹_K ⟶ B` of `K`-schemes,

there is a morphism `z : Spec K ⟶ B.X.left` with

```text
f = (ProjectiveLine (Spec K) ↘ Spec K) ≫ z.
```

Here `ProjectiveLine S` is the projective line `ℙ¹_S = ℙ(ULift (Fin 2); S)` of
the `weil-conjectures` package (`WeilConjectures.AlgebraicGeometry.ProjectiveSpace`)
and `ProjectiveLine S ↘ S` is its structure morphism. The conclusion says that
`f` factors through the point `Spec K`: it is the constant map whose value is
the `K`-point `z` of `B`. The proposition does not ask `z` to be a section of
`B.X.hom`; this follows, since `ℙ¹_K` has `K`-points (for instance the point at
infinity `ProjectiveLine.infinity`), so that `z` is the composite of such a
point with `f`.

## Mathematical origin

J. S. Milne, *Abelian varieties* (registered as
`milne-abelian-varieties-1986-author-2022`), Corollary 3.8 (PDF p. 5):
"Every rational map `f : P¹ ⇢ A` is constant." There `A` is an abelian
variety over a field `k`. The proposition here is the case of morphisms,
which are the rational maps defined everywhere; it is stated for an arbitrary
field `K`, the generality of the source.

Milne's proof regards `P¹ ∖ {∞}` as a group variety under addition and
`P¹ ∖ {0, ∞}` as one under multiplication and uses that a map from a group
variety to an abelian variety is a homomorphism followed by a translation
(Corollary 3.6). A route closer to the tools of the `weil-conjectures` package
uses rigidity. The translations `x ↦ x + t` of `ℙ¹` fixing `∞` form an action
`τ : ℙ¹_K × 𝔸¹_K ⟶ ℙ¹_K`, given in homogeneous coordinates by
`([a : b], t) ↦ [a + t b : b]`: on the affine chart `[x : 1]` it is
`(x, t) ↦ x + t`, and on the chart at infinity `[1 : z]` it is
`(z, t) ↦ [1 + t z : z]`. The morphism
`g(x, t) = f(τ(x, t)) - f(x)` sends `ℙ¹_K × {0}` to the unit of `B`; since
`ℙ¹_K` is proper, geometrically connected and geometrically reduced and `𝔸¹_K`
is connected, the rigidity lemma (`AlgebraicGeometry.exists_eq_snd_comp` in
`WeilConjectures.AlgebraicGeometry.AbelianVariety.Rigidity`) gives
`g(x, t) = h(t)` for a morphism `h : 𝔸¹_K ⟶ B`. Evaluating at `x = ∞`, which
`τ` fixes, gives `h = 0`, so `f(x + t) = f(x)`; at `x = 0` this says that `f`
is constant on the affine chart, which is dense in the reduced scheme `ℙ¹_K`,
and `B` is separated, so `f` is constant.
