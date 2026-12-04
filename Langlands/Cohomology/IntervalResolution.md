# The direct image of an injective resolution along the cylinder projection

Let `J` be an injective resolution of `LocallyConstantFunctions.sheaf (cyl X) R M` and
`proj X : cyl X ⟶ X` the projection.

- `exists_eq_comp_proj` and `comap_proj_injective`: a locally constant function on the
  inverse image of an open set `V` of `X` is constant on the interval fibers, so it is the
  composite with the projection of a unique locally constant function on `V`. In particular
  `LocallyConstantFunctions.comapHom R M (proj X)` is a monomorphism (`mono_comapHom_proj`).
- `pullback_preservesFiniteLimits` and `pushforward_preservesInjectiveObjects`: inverse image
  of module sheaves is left exact, so direct image preserves injective objects, for spaces in
  any universe `u`.
- `pushforwardComplex J` is the termwise direct image of `J`. `pushforwardAug J` is its
  augmentation: composition with the projection followed by the direct image of the
  augmentation `aug0 J` of `J`.
- `exact_pushforward_succ`: in positive degrees the direct image complex is exact. This is
  `IntervalProjection.exists_primitive_preimage` read through
  `TopologicalLocalExactness.exact_iff_locally`.
- `exact_pushforwardAug`: at the augmentation it is exact. A cocycle of degree zero over the
  inverse image of `V` is the augmentation of a locally constant function there
  (`J.isLimitKernelFork`), and by `exists_eq_comp_proj` that function comes from `V`.
- `pushforwardResolution J` is the resulting injective resolution of
  `LocallyConstantFunctions.sheaf X R M`, with cocomplex `pushforwardComplex J`.
