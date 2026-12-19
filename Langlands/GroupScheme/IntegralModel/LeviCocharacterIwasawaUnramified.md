# Iwasawa decomposition along a central cocharacter of a Levi subgroup: unramified descent

Module `Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawaUnramified`. It proves
`Langlands.GroupScheme.LeviCocharacterIwasawaStatement` (module
`Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawa`, whose page fixes the notation) as
the theorem `Langlands.GroupScheme.leviCocharacterIwasawa`, for every universe `u`.

For the proof through a cocharacter centralizer that is a torus, see
[the centralizer argument](LeviCocharacterIwasawaProof.md).

Throughout, `F` is a nonarchimedean local field, `𝒪 = 𝒪[F]`, `L = inertiaFixedField F` is the
maximal unramified extension and `𝒪_L = fixedFieldIntegers F` its integers. The generic
cocharacter of a cocharacter `χ` of a model `𝒳` over `𝒪` is
`𝒳.genericCocharacter χ = Dynamic.baseChangeCocharacter (Spec.algebraMap 𝒪 F) χ ≫ 𝒳.genericIso.hom`.

## Auxiliary results

1. `IntegralModel.nonempty_hom_comp_genericTorusMap`. Let `R` be a domain with fraction field
   `K`, `P` a model over `R` whose group is isomorphic to `𝔾_m` (by `ε`), `N` a model over `R`,
   `T` a split torus over `R` with a homomorphism `i : T ⟶ N.group`, and `ψ` a homomorphism from
   the generic group of `P` to `T_K`. Then `ψ` followed by the generic fibre of `i`
   (`N.genericTorusMap T i`) extends to a model morphism `P ⟶ N`. Proof: the cocharacter of
   `T_K` obtained from `ψ` through `ε` and the generic isomorphism of `P` is the base change of a
   cocharacter `χ` of `T` (`IsSplitTorus.existsUnique_baseChangeCocharacter`); the extension is
   `ε ≫ χ ≫ i`, and the compatibility with the generic isomorphisms is a computation with
   `Functor.map_comp`.

2. `IntegralModel.mem_centralizer_of_isRepresentedBy`. If `m : M ⟶ G` represents
   `Z_G(ν ≫ m)`, then every point of `M` lies in `Z_M(ν)`: `m` is a monomorphism, its points are
   exactly `Z_G(ν ≫ m)`, and `Dynamic.mem_centralizer_comp_iff` pulls the centralizer back
   along `m`.

3. `IntegralModel.exists_cocharacter_of_central`. Let `ℳ` be a model over `𝒪` of `M` with
   `IsReductive ℳ.group`, and `ν : 𝔾_m ⟶ M` a cocharacter that every point of `M` centralizes.
   Then `ν = ℳ.genericCocharacter χ` for a cocharacter `χ` of `ℳ.group`. Proof:
   - `M` is connected reductive (the generic fibre of `ℳ`, by
     `IsReductive.isConnectedReductive_algebraMap` and `IsConnectedReductive.of_iso`), and so is
     the special fibre of `ℳ`.
   - `exists_isMaximalSplitTorus_baseChangeUnramified` gives a split torus `T` over `𝒪_L` with
     `i : T ⟶ ℳ_{𝒪_L}` whose generic fibre `j : T_L ⟶ M_L` is a maximal torus.
   - `M_L` is connected reductive (`isReductive_baseChangeUnramified`), so
     `maximalTorusCentralizer` gives `torusCentralizer j = range j`; `j` is a closed immersion,
     hence represents its range.
   - The base change `ν_L` of `ν` is again central (`Dynamic.centralizer_baseChange`), so it
     commutes with the points of `j` (`Dynamic.commute_cocharacter_of_mem_centralizer`); hence
     `range ν_L ≤ torusCentralizer j = range j`, and `ν_L` factors through `T_L`
     (`SubgroupFunctor.IsRepresentedBy.factorHom`).
   - Result 1, applied to the base change of the multiplicative model `multiplicative 𝒪 F` to
     `𝒪_L`, extends `ν_L` to a model morphism over `𝒪_L`; so `ν_L` maps integral points to
     integral points, and `unramifiedSmoothHomExtension` (the source model is smooth,
     `multiplicative_isSmooth`) gives a model morphism `multiplicative 𝒪 F ⟶ ℳ` extending `ν`.
     Its underlying homomorphism is `χ`.

4. [`IntegralModel.mem_integralPoints_of_unipotent_mul`](DynamicLimitIntegrality.md):
   for a model `𝒳` over a domain `R` with fraction field `K` of a group `G`
   that is separated over `K`, a cocharacter `χ`
   of `𝒳.group` with generic cocharacter `χ_K`, `w ∈ U_G(χ_K)(K)`, `y ∈ Z_G(χ_K)(K)` and
   `w y ∈ 𝒳(R)`, the point `y` is integral. Proof: the `χ_K`-limit of `w y` is `y`
   (`Dynamic.HasLimit.mul`, `Dynamic.hasLimit_of_mem_centralizer`), so `w y` lies in
   `P_G(χ_K)`, the generic fibre of the closed dynamic parabolic `Dynamic.Affine.parabolicHom χ`
   of `𝒳.group` (`isRepresentedBy_generic_parabolic`). By
   `integralPoints_inf_range_genericHom`, `w y` is the image of an `R`-point `p` of that
   parabolic; the orbit of `p` extends over `𝔸¹_R`, its base change to `K`
   (`Dynamic.hasLimit_baseChange_iff`) has the integral value at `0` as limit, and uniqueness of
   limits (`Dynamic.HasLimit.unique`) identifies this value with `y`.

## The main theorem

Let `χ` be the cocharacter of `ℳ` given by results 2 and 3, and `λ = χ ≫ φ.hom` for a model
morphism `φ : ℳ ⟶ 𝒢` extending `m`; then `𝒢.genericCocharacter λ = ν ≫ m` by the compatibility
`φ.generic_comm`. As in result 3, `G` and the special fibre of `𝒢` are connected reductive, and
`G` is affine.

- Iwasawa decomposition. `IntegralModel.cellIwasawa` writes `g = p k` with `k ∈ 𝒢(𝒪)` and `p`
  in the image of the chosen dynamic parabolic of `𝒢.genericCocharacter λ = ν ≫ m`
  (`IntegralModel.isRepresentedBy_cellParabolicHom`), so `p ∈ P_G(ν ≫ m)(F)`. Its limit `l`
  (the value at `0` of the orbit extension) lies in `Z_G(ν ≫ m)(F)`
  (`Dynamic.HasLimit.mem_centralizer`), which is the image of `m`, so `l = m(x)`. The point
  `u = p l⁻¹` has limit `l l⁻¹ = 1` (`Dynamic.HasLimit.mul`, `Dynamic.HasLimit.inv`), so
  `u ∈ U_G(ν ≫ m)(F)` (`Dynamic.mem_unipotent`), and `g = u m(x) k`.
- Integrality. `m(x) ∈ Z_G(ν ≫ m)(F)` because `m` represents this centralizer. Result 4 for `𝒢`
  and `λ` gives `m(x) ∈ 𝒢(𝒪)`, so `x` lies in `𝒢(𝒪) ∩ M(F) = ℳ(𝒪)`.

## Relation to the sketched proof

The statement page extends `ν` to `ℳ` through the centre of `ℳ`, a group of multiplicative type
split over an unramified extension. The Lean proof uses instead a split maximal torus of `ℳ`
over `𝒪_L`, through which the central cocharacter `ν_L` factors because a maximal torus of a
connected reductive group is its own centralizer, and then descends the extension from `𝒪_L` to
`𝒪`. The integrality argument is the sketched one: the orbit map of an integral point of the
parabolic extends over `𝔸¹_𝒪`, here obtained from the integral points of the closed integral
dynamic parabolic.
