# Immersions and the middle upper bound

`Langlands.Geometry.Perverse.pull ℓ f` restricts the derived inverse image of internal modules along a scheme morphism $f$ to the full bounded constructible subcategories `Db`. It uses `ProEtale.CondensedRing.boundedConstructible_leftDerivedUpperStar_obj_of_scheme` from the pinned WeilConjectures library. This definition needs no base field, finiteness or separatedness assumption.

`ImmersionSupportStatement` states three compatibility properties.

* For an immersion $j:Y\to X$ and $y\in Y$, the degree $q$ stalk of $K$ at $j(y)$ vanishes exactly when that of $j^*K$ at $y$ vanishes. This compares vanishing without choosing an identification of the two algebraic closures of residue fields.
* The middle upper bound `le ℓ X n` passes to $j^*K$ for any immersion.
* If $X$ is locally of finite type over a field and the images of two immersions cover $X$, their two pullbacks jointly detect this bound. In particular the criterion applies to an open subscheme and its closed complement.

This is an internal consequence of the definition by stalks and closure dimensions. An immersion induces the topology on point closures. The reverse dimension inequality needed for detection comes from `Scheme.Hom.topologicalKrullDim_closure_singleton_apply_le` in `WeilConjectures.AlgebraicGeometry.ClosurePointDimension`, which uses the hypothesis on the target over a field. The statement does not require existence of a middle truncation.
