# Tori conjugate to the pinned torus are maximal

The module `Langlands.Endoscopy.TransferFactor.ConjugatingIsoMaximal` states
`Langlands.Endoscopy.TransferFactor.ConjugatingIsoMaximalTorusStatement`. The file states the
result and does not prove it.

## Statement

Let `K` be a separable closure of a field `F` (`IsSepClosure F K`), `G` a connected reductive
group over `F`, affine and locally of finite type over `Spec F`, and `d : GaloisPinningData F K G`
pinning data, whose split pinning `d.toSplitPinning` has the maximal torus
`ῑ : T̄ → G_K`. Let `T` be a commutative group scheme over `F`, `i : T → G` a homomorphism,
`h ∈ G(K)` and `e : T̄ ≅ T_K` with `IsConjugatingIso d i h e` (module
`Langlands.Endoscopy.TransferFactor.SplittingInvariant`): for every `K`-point `t̄` of `T̄`,
`i(e(t̄)) = h ῑ(t̄) h⁻¹` in `G(K)`. Then `IsMaximalTorus i`.

## Mathematical justification

This is the situation of a maximal torus `T` of `G` together with an inner conjugation
`Int(h)` carrying a pinned maximal torus `T̄` onto `T_K` (Langlands–Shelstad, *On the definition
of transfer factors*, Math. Ann. 278 (1987), §2.3, the setting of the splitting invariant;
literature id
`langlands-shelstad-1987-definition-transfer-factors`). The statement records that the
hypothesis on `K`-points alone determines that `T` is a maximal torus:

1. `T̄` is a split torus over the separably closed field `K`, so it is reduced and its
   `K`-points are dense; `G_K` is separated. The homomorphisms `i_K ∘ e` and `Int(h) ∘ ῑ` from
   `T̄` to `G_K` agree on `K`-points, hence are equal.
2. `ῑ` is a maximal torus (`SplitPinning.isMaximalTorus`) and `Int(h)` an automorphism of `G_K`,
   so `i_K = Int(h) ∘ ῑ ∘ e⁻¹` is a maximal torus of `G_K`.
3. Closed immersions descend along the faithfully flat quasi-compact morphism
   `Spec K → Spec F`, so `i` is a closed subgroup, and `IsMaximalTorus.of_baseChange`
   (module `Langlands.GroupScheme.Torus.MaximalBaseChangeReflection`) gives
   `IsMaximalTorus i`.
