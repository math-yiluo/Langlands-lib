# Products of ideal sheaves of graphs of sections

The module `Langlands.AbelianScheme.CurveGraphProductLocal` compares two
families of sections whose graphs have the same product of ideal sheaves. The
main result is a local permutation lemma, `exists_perm_open_eq`. Suppose
`∏ᵢ I_{xᵢ} = ∏ⱼ I_{yⱼ}` and, at a point `t`, the graph points of the `xᵢ` are
pairwise different. Then on a neighbourhood of `t` the family `y` is a
permutation of `x`.

## Setting

Let `f : X ⟶ S` be a morphism of schemes and `T` an object of `Over S`. A
`T`-point `x : T.left ⟶ X` with `x ≫ f = T.hom` has the graph

```text
graphSection f x hx = pullback.lift x (𝟙 T.left) _ : T.left ⟶ X ×_S T,
```

a section of the projection `X ×_S T ⟶ T`. When `f` is separated it is a
closed immersion (`AlgebraicGeometry.isClosedImmersion_lift_id` in
`WeilConjectures/AlgebraicGeometry/Hilbert/Curve.lean`), with ideal sheaf
`(graphSection f x hx).ker`. This is the ideal sheaf
`(curveGraphDivisor c x hx).1` of the module
`Langlands.AbelianScheme.CurveJacobianPair`.

## Contents

The first three lemmas concern ideal sheaves on a scheme `Q`.

- In `le_ker_of_mul_le_ker`, let `g : Y ⟶ Q` and let `I`, `J` be ideal sheaves on
  `Q` with `I * J ≤ g.ker`. If the image of `g` lies in the complement of the
  support of `J`, then `I ≤ g.ker`. Near every point `y` of `Y` some local
  section `b` of `J` is invertible at `g y`. For a local section `a` of `I`,
  `g^*(a) g^*(b) = 0`, so the germ of `g^*(a)` at `y` vanishes.
- `exists_mem_support_of_mem_support_prod` uses
  `Scheme.IdealSheafData.support_mul` to place a point of the support of a
  finite product in the support of some factor.
- `prod_le_of_mem` shows that a finite product of ideal sheaves is contained
  in each factor.

The basic graph lemmas use separatedness of `f` when identifying the support
of a graph ideal.

- `support_ker_graphSection` identifies the support of the ideal sheaf of a
  graph with its image.
- `graphSection_eq_of_eq` shows that coincidence of graph points over `t`
  and `t'` forces `t = t'`.
- `graphSection_comp_map` shows that the graph of `g.left ≫ x` for
  `g : T' ⟶ T`, followed by the base change map `X ×_S T' ⟶ X ×_S T`, equals
  `g.left` followed by the graph of `x`.
- By `graphSection_ne_of_comp`, if the graph points of a family `x` over
  `g.left t'` are pairwise different, so are those of the family
  `g.left ≫ xᵢ` over `t'`.

The remaining lemmas compare two families `x, y : Fin d → (T.left ⟶ X)` with
`∏ᵢ (graphSection f (x i) _).ker = ∏ᵢ (graphSection f (y i) _).ker`.

- By `exists_graphSection_eq_of_prod_eq`, for every `j` and every `t`, the graph
  point of `yⱼ` over `t` is the graph point of some `xᵢ` over `t`. It lies in
  the support of `I_{yⱼ}`, hence of the product, hence of some `I_{xᵢ}`, which
  is the image of the graph of `xᵢ`.
- By `graphSection_notMem_range`, if the graph points of the `xᵢ` over `t`
  are pairwise different, the graph point of `xᵢ` over `t` lies in the
  complement of the image of each graph of `x_{i'}` with `i' ≠ i`.
- By `exists_perm_graphSection_eq`, if the graph points of the `xᵢ` over `t` are
  pairwise different, there is a permutation `σ` of `Fin d` such that the graph
  point of `yⱼ` over `t` is that of `x_{σ j}` for every `j`. The assignment of
  the previous item, applied in both directions, is surjective, hence
  bijective.
- By `exists_open_eq_of_graphSection_eq`, if the graph points of `yⱼ`
  and `xᵢ` over `t` coincide, then `yⱼ` and `xᵢ` agree on an open
  neighbourhood `O` of `t`. Let `J` be the product of the `I_{x_{i'}}` with
  `i' ≠ i`. Take for `O` the preimage, under the graph of `yⱼ`, of the
  complement of the support of `J`. Then `I_{xᵢ} * J = ∏ I_y ≤ I_{yⱼ}`, which
  is contained in the kernel of the restriction of the graph of `yⱼ` to `O`.
  By `le_ker_of_mul_le_ker` this restriction kills `I_{xᵢ}`, so it factors
  through the graph of `xᵢ` (`IsClosedImmersion.lift`). Comparing the two
  projections of `X ×_S T` gives `yⱼ = xᵢ` on `O`.
- By the local permutation lemma `exists_perm_open_eq`, if the graph points of
  the `xᵢ` over `t` are pairwise different, there are a permutation `σ` and an
  open neighbourhood `W` of `t` with `W.ι ≫ yⱼ = W.ι ≫ x_{σ j}` for all `j`.
  The set `W` is the intersection of the neighbourhoods of the previous item.

## Mathematical origin

The local permutation lemma is the scheme-theoretic form of a classical fact.
An effective divisor `Σᵢ [xᵢ]` determines the multiset of its points.
Moreover, where the points are distinct, the divisor is locally the disjoint
union of the graphs, so that it determines the sections themselves locally.
The module proves it with the comparison of supports and the cancellation
lemma `le_ker_of_mul_le_ker`, both direct consequences of the definitions of
ideal sheaves and their supports in Mathlib.
