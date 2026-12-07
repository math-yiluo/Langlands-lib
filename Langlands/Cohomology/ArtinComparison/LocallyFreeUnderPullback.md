# Inverse image of finite locally free sheaves on ringed spaces

A finite free trivialization on an open pulls back to a trivialization on its
inverse image. `IsFiniteLocallyFreeModule.pullback` uses this on an open
neighborhood of the image of each point.

Suppose the morphism of scalar sheaves identifies the structure sheaf with
the direct image of the structure sheaf of the source. Then the unit of
inverse and direct image is an isomorphism on every finite locally free
module. On a trivializing open, the scalar comparison factors through the
unit on the rank-one free module by the adjunction and preservation of the
rank-one free module by pullback. This proves that the unit is an isomorphism
on each rank-one summand. Pullback preserves coproducts as a left adjoint. Direct
image preserves finite coproducts because it is additive. Applying the unit
to the finite coproduct proves the claim on the free module. The unit commutes
with restriction by `pullbackOverOpens_homEquiv`.
The local isomorphisms then give `IsFiniteLocallyFreeModule.isIso_pullbackUnit`.
The definition `IsFiniteLocallyFreeModule.pullbackUnitIso` bundles the unit
as an isomorphism under this hypothesis.

This is the finite locally free case of the adjunction step in SGA 1,
Exposé XII, Théorème 4.4, proof part 2 (printed p. 250, PDF p. 266).
