# Additivity and pullback of the first Chern class

`Langlands.Geometry.firstChern_properties` proves `FirstChernStatement`.
The two identities can be checked in the ambient derived category because
the bounded constructible category is a full subcategory.

* `firstChern_mul` applies `DerivedChern.additive` to the two line bundles,
  using `firstChern_exact` for the structural map. Addition in the full
  subcategory is induced by addition in the ambient category.
* `firstChern_pullback` uses that $\ell$ is nonzero in the base field.
  After passing to the ambient category, the pullback is left derived
  inverse image and the inverse of the monoidal unit comparison is the
  derived unit isomorphism. The shifted Tate comparison is the lift along
  the full inclusion of `upperStarShiftTateTwistDerivedIso`. Thus the
  claimed square on $Y\to X$ is `DerivedChern.naturality` for the underlying
  scheme morphism and the structure morphism of $X$, with exactness on
  both schemes supplied by `firstChern_exact`.

The first identity also holds for finite type schemes over fields of
characteristic different from $\ell$ without the separatedness or positive
characteristic hypotheses. The pullback identity uses the bounded
constructible inverse image for separated finite type schemes over a
field of positive characteristic different from $\ell$.
