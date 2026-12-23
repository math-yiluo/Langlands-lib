# Proof of Kaletha's Corollary 3.7(1)

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), Corollary 3.7(1) (printed p. 575). The module proves
`anisotropicTorusRestriction : AnisotropicTorusRestrictionStatement`, stated in
`Langlands.Endoscopy.Rigid.CorollaryStatement`: if the connected reductive group `G` over `F` has an
anisotropic maximal torus `T` and `Z → G` is finite central, the restriction
`schemeRestriction W hz : H¹(u → W, Z → G) → Hom(u, Z)^Γ` is surjective, for a canonical
extension `W` (`UExtension.IsCanonical`): every `φ ∈ Hom(u, Z)^Γ` (`InvariantHom`) is the
restriction to `u` of a class.

The proof follows the source's argument: `H²(Γ, T(K)) = 0`, so `φ`, viewed in `T(K)`, extends to a
rigid cocycle of `T`, whose image in `G` restricts to `φ`.

## Helpers (namespace `AnisotropicTorusRestriction`)

- `charZero_of_isLocalInvariant`: a field with a local invariant has characteristic zero (in the
  nonarchimedean case this is part of `IsLocalInvariant`; `ℝ` and `ℂ` have characteristic zero).
- `smul_xi_mul`: for a section `s` of `W → Γ` with `ξ_s(σ, τ) = s(σ) s(τ) s(στ)⁻¹ ∈ u`, the
  cocycle identity `σ(ξ_s(τ, ρ)) · ξ_s(σ, τρ) = ξ_s(σ, τ) · ξ_s(στ, ρ)`, from
  `W.incl (σ • x) = s(σ) · x · s(σ)⁻¹` (`UExtension.conj_incl`) and injectivity of `W.incl`.
- `continuous_xi`: `ξ_s` is continuous on `Γ × Γ` when `s` is, since `W.incl` is a closed
  embedding (`Transgression.isClosedEmbedding_incl`).

## The proof of `anisotropicTorusRestriction`

1. The canonical extension provides a continuous section `s` with its cocycle `ξ_s`, bundled as a
   `UExtension.SectionDatum` `D`.
2. Let `i_K : T(K) → G(K)` be the map on `K`-points (`GroupScheme.affinePointsTarget`); it is
   Galois-equivariant (`affinePointsTarget_smul`) and injective because a maximal torus is a
   monomorphism.
3. `Z(K) ⊆ i_K(T(K))`: a point of `Z(K)` commutes with every point of `T` (`IsCentral`), so it lies
   in the centralizer `torusCentralizer i`, which is the image of `T` by
   `maximalTorusCentralizer`.
4. Hence `φ` factors as `i_K ∘ φ_T` with `φ_T : u → T(K)`. It is algebraic: a factorization of `φ`
   through a level `u → u_l → G(K)` lands in `i_K(T(K))` because `u → u_l` is surjective
   (`levelProjSurjectiveViaSepClosed`, which needs characteristic zero). It is Galois-equivariant
   because `φ` and `i_K` are, and takes values in `Z_T = i_K⁻¹(Z(K))`.
5. `φ_T ∘ ξ_s` is a `2`-cocycle of `Γ` in `T(K)`: it is locally constant (`φ_T` is locally constant
   by `Transgression.IsAlgebraicHom.isLocallyConstant`, and `ξ_s` is continuous) and satisfies the
   cocycle identity by `smul_xi_mul`. By
   `AnisotropicTorusH2.isTwoCoboundary_of_isAnisotropic` it is the coboundary of a locally
   constant `b : Γ → T(K)`.
6. `sectionCocycle D φ_T b` is a rigid cocycle of `T` with values in `Z_T`, restricting to `φ_T` on
   `u` (`restrictCocycle_sectionCocycle`). Its image `mapRigidCocycle W i_K` in `G` gives the
   required class `RigidH1.mk W _`, whose restriction to `u` is `i_K ∘ φ_T = φ`.
