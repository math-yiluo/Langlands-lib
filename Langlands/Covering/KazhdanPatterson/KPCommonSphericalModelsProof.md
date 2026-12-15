# Uniformity of the outside fixed line

`kpCommonSphericalModels` proves `KPCommonSphericalModelsStatement`. Apply `kpDiscreteSphericalComponent` to the original nonzero summand $V$. Intersect its cofinite set with the finite places at which the lifted level is open. The latter set is cofinite by injectivity of `Sum.inl`. This choice precedes the choice of $X$ and of the shared model.

At any such place the lifted level is compact by `isCompact_kpLiftedLevel`. The common model has a fixed vector for the transported level by its isotypy in $V$. It is genuine by `kpFinitePlace_genuine_of_isotypic` applied to the same occurrence. As the place is tame, `kpDiscreteSphericalLine` then bounds the dimension of that fixed space by one.

Pull back the representation to the original local cover. The local equivalence preserves admissibility and irreducibility. `kpFactorApply` identifies the two adelic embeddings, so `kpIsotypicPullback` carries the isotypy in $X$ to this pullback. Finally `fixedVectors_comp_eq_map` identifies the fixed subspaces, giving both nonvanishing and the dimension bound there.
