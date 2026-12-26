# Differentials of conjugating isomorphisms of tori

Let `G` be a group scheme over a field `F`, `K` an extension of `F`, and `d` Galois pinning
data for `G` over `K`, whose split pinning has the torus `T̄` with inclusion `incl : T̄ → G_K`.
For a commutative group scheme `T` over `F` with a homomorphism `i : T → G`, an isomorphism
`e : T̄ ≅ T_K` is *conjugating by* `h ∈ G(K)` (the Library predicate `IsConjugatingIso d i h e`)
when `i(e(t̄)) = h · t̄ · h⁻¹` for every `K`-point `t̄` of `T̄`, the points of `G_K` being read in
`G(K)`. This is how the Library records that the pinned torus is a `G(K)`-conjugate of `T_K`.

The module shows that, for `K` algebraically closed, the pointwise identity is an identity of
homomorphisms of group schemes over `K`, and differentiates it.

## Declarations

Namespace `Langlands.Endoscopy.TransferFactor`.

- `IsConjugatingIso.hom_eq hc` (assuming `[IsAlgClosed K]`, `G` affine and locally of finite
  type): `e ≫ i_K = incl ≫ Int(h)` as homomorphisms `T̄ → G_K`, where `Int(h)` is the inner
  automorphism `((G_K).innerIso h).hom` of `G_K` at the `K`-point of `G_K` defined by `h`
  (`Weighted.GeometricLie.sectionOver K h`).
- `IsConjugatingIso.targetMapLinear_eq hc ξ` (assuming moreover that `T` and `T̄` are affine):
  for a tangent vector `ξ ∈ Lie(T̄)(K)`, `d(i_K)(de(ξ)) = Ad(h)(d incl(ξ))`, the right side
  written as `adjoint` of `G_K` at the constant point `h` applied to the toral vector
  `Ngo.toralVector d.toSplitPinning ξ`.

## Proofs

`hom_eq`: the pinned torus `T̄` is a split torus, hence smooth over `K`, hence reduced (the
Library theorem `SmoothReducedProof.isReduced_of_smooth_over_field`). Two homomorphisms from a
reduced scheme of finite type over an algebraically closed field to an affine scheme agree when
they agree on `K`-points (`hom_ext_of_basePoints`). On a `K`-point `t̄`, the left side gives
`i(e(t̄))` by definition, and the right side gives `h · t̄ · h⁻¹` by the Library formula for the
inner automorphism on points (`comp_innerIso_hom`, `constantPoint_base`), after identifying the
point `sectionOver K h` with `h` (`LieKernel.basePoints_sectionOver`).
The two agree by the conjugating hypothesis.

`targetMapLinear_eq`: apply the differential to both sides of `hom_eq`. Differentials compose
(`Lie.targetMapLinear_comp`) and the differential of an inner automorphism is the adjoint action
at the corresponding point (`Lie.targetMapLinear_innerIso`); the toral vector is by definition
the differential of the inclusion.
