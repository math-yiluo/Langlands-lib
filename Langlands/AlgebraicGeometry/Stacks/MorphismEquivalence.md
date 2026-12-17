# Scheme fibres of a fibrewise equivalence

`Langlands.AlgebraicGeometry.Stacks.MorphismEquivalence` derives the
representability of fibrewise equivalences from the framed description of
two-fibres in `Langlands.AlgebraicGeometry.Stacks.Morphism`.

Let $\alpha:F\to G$ be a strong transformation of pseudofunctors on schemes
over $S$. Assume the fibres of $G$ are groupoids. If every component of
$\alpha$ is an equivalence, `morphismFiberIsoOfEquivalence` identifies the
presheaf of framed classes over $\eta\in G(T)$ with the presheaf represented
by $\mathrm{id}_T$.

To construct a framed object over $Z\to T$, take an essential preimage of
the restriction of $\eta$ to $Z$. For uniqueness of its class, first factor
one comparison arrow through another by a vertical arrow in the total
category of $G$. In `FramedObject.factor_vertical` the fibre component of
this vertical arrow is obtained by inverting the factor contributed by the
second comparison and the composition constraint. This uses the groupoid
hypothesis. `full_total_of_full` lifts a morphism through the functor of
total categories by undoing the naturality isomorphism and using fullness
in the source fibre of the arrow. This lift preserves the base arrow, so
the two frames are related. The resulting singleton sets of classes give
the natural isomorphism.

Componentwise faithfulness then gives
`representableBySchemes_of_equivalence`. For any morphism property that
holds on identity maps, the identity schemes also provide the scheme charts
in `hasRepresentableProperty_of_equivalence`. Neither result needs descent.
