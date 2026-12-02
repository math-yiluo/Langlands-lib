# The toric orthogonality from its finite-level form

The module `Langlands.AbelianScheme.StrictHenselianFiniteToricWeilOrthogonalityReduction`
proves

`strictHenselianToricWeilOrthogonality_of_finite :
StrictHenselianFiniteToricWeilOrthogonalityStatement → StrictHenselianToricWeilOrthogonalityStatement`

(at a universe `u`): the vanishing of the finite-level Weil pairings of `n`-torsion points of
the Néron model, one reducing into the torus and the other into the identity component,
implies the orthogonality of the toric part `sp⁻¹ (V_ℓ(t) w)` to the fixed part `V` of the
rational `ℓ`-adic Tate module under the Weil pairing along the Mumford homomorphism `λ_M` of
an ample line bundle `M`. The two propositions are described on their own Markdown pages
(modules `Langlands.AbelianScheme.StrictHenselianFiniteToricWeilOrthogonalityStatement` and
`Langlands.AbelianScheme.StrictHenselianToricWeilOrthogonalityStatement`). The module also
proves four auxiliary lemmas and an integral form of the reduction.

The argument is the passage from finite level to Tate modules, as in part a) of the proof of
SGA 7 I, Exposé IX, Théorème 2.4, where the pairing (2.4.1) on Tate modules is obtained from
the finite-level pairings of the biextension. Its Lean form, in particular the scaling by the
exponent `e` of the component group below, is derived for the Library's encoding: the fixed
vectors are rational Tate vectors of integral points of the Néron model (module
`Langlands.AbelianScheme.StrictHenselianInertiaInvariantTateProof`), and these integral
points need not reduce into the identity component. Ampleness of `M` is not used: the proof
works for the pairing along the Mumford homomorphism of any line bundle on `A`.

## Auxiliary lemmas

In this section `S` is a scheme, `Ω` a field and `s : Spec Ω → S` a morphism;
`Tate.pointRestriction s G` restricts `S`-points of a group `G` over `S` to `s`
(module `Langlands.AbelianScheme.Tate.FixedTorsionRationalPoints`) and
`GroupScheme.Tate.pointLevelMap` applies a homomorphism of point groups to `n`-torsion points.

- `kernelLift_pointRestriction`: for a commutative group `G` over `S` and an `n`-torsion
  `S`-point `x`, the morphism `GroupScheme.Tate.kernelLift` into the kernel of
  multiplication by `n` of the restriction of `x` to `s` is the composite of
  `Tate.basePoint s` with the kernel lift of `x`. Proof: both sides are sent by
  `GroupScheme.Tate.kernelLevelEquiv` to the same `n`-torsion point, since
  `GroupScheme.Tate.toSection_injective` reduces this to the composite with the kernel
  inclusion, which is `kernelLift_ι` after reassociating.
- `finiteWeilLevelBilinearMap_pointRestriction_eq_zero`: for an abelian scheme `A` over a
  quasi-separated `S` with the dual data of the level-`n` Weil pairing
  `finiteWeilLevelBilinearMap` (module `Langlands.AbelianScheme.Tate.WeilIntegral`), if the
  pairing of an `n`-torsion `S`-point `x` of `A` and an `n`-torsion `S`-point `y` of the dual
  is zero, then so is the pairing of their restrictions to `s`. Proof: by
  `finiteWeilLevelBilinearMap_apply` the value is the scheme pairing composed with the
  product of the kernel lifts; by `kernelLift_pointRestriction` the restricted value is
  `Tate.basePoint s` composed with the unrestricted one, which is the unit section.
- `Langlands.TateTwist.eq_zero_of_evaluation_eq_zero`: an element of the integral Tate twist
  `TateTwist.Integral R p` all of whose coordinates `TateTwist.evaluation R p m` vanish is
  zero (extensionality of the subtype of sequences).
- `levelMap_pointLevelMap_pointRestriction`: for a homomorphism `f : G ⟶ H` of commutative
  groups over `S`, applying `GroupScheme.Tate.levelMap` with `f` commutes with restricting
  `n`-torsion points to `s`. Proof: `GroupScheme.Tate.toSection_injective` and associativity
  of composition.

## The integral form

`nsmul_primeWeilAlongHomBilinearMap_geometricPoints_eq_zero`. Let `W`, `L`, `A`, `N`, `d`
and the monomorphism `t` from the split torus `T` of rank `d` be as in the target, `s` a
point of `Spec L` with values in a field `Ω`, `ℓ` a prime invertible in `W`, `P` and
`compatibility` the prerequisite proofs, `M` a line bundle on `A` and
`λ_M = PolarizedFiniteLevel.lineBundleMumford P A Wd M` its Mumford homomorphism, with
`Wd = PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A`. Let `a` and `c`
be integral `ℓ`-adic Tate vectors of the integral points of `N`
(`GroupScheme.Tate.PrimeAdic.Integral N.group.toGrp (Over.mk (𝟙 (Spec W))) ℓ`). Let `b` be
an integral `ℓ`-adic Tate vector of the `k`-points of the torus `T`
(`GroupScheme.Tate.PrimeAdic.Integral T.toGrp (Over.mk (𝟙 (Spec k))) ℓ`), that is, a
compatible sequence whose `m`-th coordinate `b.val m` is an `ℓ^m`-torsion `k`-point of `T`.
Assume that the image of `a` under the Tate map of reduction equals the image of `b` under
the Tate map of `t`: `pointMap ℓ N.specialPointsHom a = PrimeAdic.map ℓ t b`.
Let `e` be a natural number such that the `e`-th power of every `k`-point of the geometric
special fibre `N_k` lies in `GroupScheme.IdentityComponent.rationalIdentityKernel`. Then

`e • primeWeilAlongHomBilinearMap … compatibility (Over.mk s) ℓ λ_M (pointMap ℓ (N.geometricPointsHom s) a) (pointMap ℓ (N.geometricPointsHom s) c) = 0`,

where `N.geometricPointsHom s` restricts integral points of `N` to the generic fibre and then
to `s`.

Proof.

1. By linearity of the pairing and of `pointMap`, the left side is the pairing of the images
   of `a` and `e • c`.
2. By `Langlands.TateTwist.eq_zero_of_evaluation_eq_zero` it suffices to show that the
   coordinate at each `m` vanishes. By `evaluation_primeWeilAlongHomBilinearMap` and
   `finiteWeilLevelBilinearMap_alongHom` (module `Langlands.AbelianScheme.Tate.WeilAlongHom`)
   it is the level-`ℓ^m` Weil pairing at `s` of the `m`-th coordinate of the image of `a`
   with the image under `λ_M` (`GroupScheme.Tate.levelMap` with `groupHom λ_M`) of the `m`-th
   coordinate of the image of `e • c`.
3. The `m`-th coordinates `x = a.val m` and `y = (e • c).val m` are `ℓ^m`-torsion integral
   points of `N`. The reduction of `x` is the image of the torus point `b.val m` under `t`,
   by the hypothesis on `a` and `b`. The reduction of `y` is the `e`-th power of the
   reduction of `c.val m` (`map_pow` of `N.specialPointsHom`), so it lies in the identity
   kernel by the hypothesis on `e`. Since `ℓ^m` is invertible in `W`, the finite-level
   statement gives that the level-`ℓ^m` pairing over `L` of the generic fibres of `x` and
   `λ_M(y)` is zero.
4. Restricting to `s` keeps it zero (`finiteWeilLevelBilinearMap_pointRestriction_eq_zero`).
   The image of a coordinate under `pointMap ℓ (N.geometricPointsHom s)` is its image under
   `pointLevelMap` of the generic restriction followed by `Tate.pointRestriction s`, and
   `levelMap_pointLevelMap_pointRestriction` moves `λ_M` past the restriction, so this is the
   coordinate of step 2.

## Proof of the main theorem

Fix the data of `StrictHenselianToricWeilOrthogonalityStatement`: `W`, `L`, `A`, `N`, `ℓ`
with `hℓ : IsUnit (ℓ : W)`, the rank `d` of the torus, the monomorphism `t`, the
algebraically closed field `Ω` with `s : Spec Ω → Spec L`, `hu`, the torus vector `w`,
`P`, `compatibility`, the ample line bundle `M` and `v` in the fixed subspace `V`, and write
`λ_M` for the Mumford homomorphism of `M`.

1. The geometric special fibre `N_k` is smooth and quasi-compact over `k` (base change of
   the smooth quasi-compact group scheme of the Néron model, `N.property`), so
   `GroupScheme.IdentityComponent.exists_pos_pow_mem_rationalIdentityKernel` (module
   `Langlands.GroupScheme.QuasiCompactComponentPowers`) gives `e > 0` such that `x^e` lies
   in the identity kernel for every `k`-point `x` of `N_k`.
2. The inverse of `N.fixedTateEquiv s ℓ hu`, followed by the inclusion of `V`, is by
   definition the rational Tate map `rationalPointMap ℓ (N.geometricPointsHom s)`. Hence
   `v = rationalPointMap ℓ (N.geometricPointsHom s) z` with `z = N.fixedTateEquiv s ℓ hu v`,
   a rational Tate vector of the integral points of `N`, and the toric vector is
   `rationalPointMap ℓ (N.geometricPointsHom s) ((N.specialTateEquiv ℓ hℓ)⁻¹ (V_ℓ(t) w))`.
   The claim is proved for every rational Tate vector `z` of the integral points of `N`.
3. Induction on `w` in the tensor product `ℚ_ℓ ⊗ T_ℓ`: both sides are additive in `w`. For
   `w = q ⊗ w₀`, `pointMap ℓ N.specialPointsHom` is bijective
   (`GroupScheme.Tate.PrimeAdic.pointMap_bijective_of_level` with
   `N.specialPointsHom_level_bijective`), which gives an integral vector `u₀` with
   `pointMap ℓ N.specialPointsHom u₀ = PrimeAdic.map ℓ t w₀`. By `specialTateEquiv_apply`,
   `rationalPointMap_tmul` and `rationalMap_tmul`,
   `(N.specialTateEquiv ℓ hℓ)⁻¹ (V_ℓ(t) (q ⊗ w₀)) = q ⊗ u₀`.
4. Induction on `z`: additivity again; for `z = r ⊗ c`, `rationalPointMap_tmul` and
   `primeRationalWeilAlongHomBilinearMap_tmul` make the pairing
   `(q r) ⊗ e_int(pointMap u₀, pointMap c)`, with `e_int` the integral pairing along `λ_M`.
   The integral form above, applied to `a = u₀`, `b = w₀`, `c` and `e`, gives
   `e • e_int(…) = 0`. Since `e ≠ 0` in `ℚ_ℓ`,
   `(q r) ⊗ e_int(…) = (q r e⁻¹) ⊗ (e • e_int(…)) = 0`.
