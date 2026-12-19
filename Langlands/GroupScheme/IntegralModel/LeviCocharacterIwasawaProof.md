# Iwasawa decomposition along a central cocharacter of a Levi subgroup: proof

Module `Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawaProof`. The theorem
`Langlands.GroupScheme.IntegralModel.leviCocharacterIwasawa` proves exactly
`Langlands.GroupScheme.LeviCocharacterIwasawaStatement.{u}` (module
`Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawa`): for reductive models `𝒢` of `G`
and `ℳ` of `M` over `𝒪 = 𝒪[F]`, a model morphism `ℳ ⟶ 𝒢` extending `m : M ⟶ G`, the condition
`𝒢(𝒪) ∩ M(F) = ℳ(𝒪)`, and a cocharacter `ν` of `M` with `Z_G(ν ≫ m)` represented by `m`,

1. every `g ∈ G(F)` is `u · m(x) · k` with `u ∈ U_G(ν)(F)`, `x ∈ M(F)`, `k ∈ 𝒢(𝒪)`;
2. if `u ∈ U_G(ν)(F)`, `x ∈ M(F)` and `u · m(x) ∈ 𝒢(𝒪)`, then `x ∈ ℳ(𝒪)`.

Here `U_G(ν)` is `Dynamic.unipotent (ν ≫ m)`. The module also proves the auxiliary results
below; none of them adds a hypothesis to the statement.

## Auxiliary results

- `isConnectedReductive_generic_of_isReductive`, `isConnectedReductive_special_of_isReductive`:
  if the group scheme of a model `𝒢` over `𝒪` is reductive (`IsReductive`), its generic group
  and its special fibre over `𝓀[F]` are connected reductive. Both come from
  `fieldReductive_of_residueReductive` (`Reductive/GenericFiberGeometry`) applied to the residue
  fibres, which are connected reductive by `IsReductive.isConnectedReductive_residueFiber`; for
  the generic group, the result is transported along `𝒢.genericIso` by
  `IsConnectedReductive.of_iso`.
- `isTorus_closedFibre_of_isTorus_special`: for a group scheme `H` over `𝒪`, if the special
  fibre `H ×_𝒪 𝓀[F]` is a torus, so is the fibre of `H` at the residue field of the closed point
  of `Spec 𝒪`. The two residue fields are identified by `closedPointResidueSpecIso`
  (`AlgebraicGeometry/DvrSmoothFibers`), whose composite with the residue-field point is
  `Spec 𝓀[F] ⟶ Spec 𝒪`; so the special fibre is the base change of the closed fibre along this
  field isomorphism (`baseChangeCompIso`), and `IsTorus.of_baseChange` (`Torus/BaseChange`)
  descends the torus property along a field extension.
- `isRelativeTorus_of_isTorus_closedFibre`: a reductive group scheme `H` over `𝒪` whose closed
  fibre is a torus is a torus over `𝒪` (`RelativeTorus.IsTorus`). `torusFibreSpreading`
  (`Torus/FibreSpreadingProof`; the fibres are connected because they are connected
  reductive) gives an open `U ⊆ Spec 𝒪` containing the closed point over which `H` is a torus.
  Every point of `Spec 𝒪` specializes to the closed point, so `U` contains every point, and the
  one-member open cover by `U` gives the claim by `RelativeTorus.IsTorus.of_openCover`
  (`Torus/Locality`).
- `exists_genericCocharacter_eq_of_central`: let `ℳ` be a model of `M` with reductive group
  scheme and `ν : 𝔾_{m,F} ⟶ M` a cocharacter that every point of `M` centralizes. Then there is
  a cocharacter `ν₀ : 𝔾_{m,𝒪} ⟶ ℳ.group` with `ℳ.genericCocharacter ν₀ = ν`. The proof:
  1. `exists_cocharacter_isTorus_specialCentralizer` (`IntegralModel/LeviMaximalCocharacter`)
     gives a cocharacter `χ₀` of `ℳ.group` whose dynamic centralizer scheme
     `Dynamic.Affine.centralizerScheme χ₀` has a torus as special fibre.
  2. `Z := DynamicCentralizer.model ℳ χ₀ …` (`IntegralModel/DynamicCentralizer`) is the model,
     with group `Dynamic.Affine.centralizerScheme χ₀`, of the generic centralizer
     `L = Z_M(ℳ.genericCocharacter χ₀)`. `L` is connected reductive by
     `dynamicCentralizerReductive`, and the special fibre of `Z.group` is a torus, hence
     connected reductive (`IsTorus.isConnectedReductive_of_fieldSplitting`); so `Z.group` is
     reductive by `isReductive_of_reductive_localField` (`IntegralModel/LocalReductivity`), and
     a torus over `𝒪` by the two previous auxiliary results.
  3. Since `ν` is central, `Dynamic.range_le_centralizer_symm` (`Dynamic/CommutingRefinements`)
     puts the image of `ν` in `Z_M(ℳ.genericCocharacter χ₀)`, which is represented by
     `Dynamic.Affine.centralizerHom`; `SubgroupFunctor.IsRepresentedBy.exists_comp_eq` factors
     `ν` as `ν' ≫ centralizerHom` with `ν' : 𝔾_{m,F} ⟶ L`.
  4. `torusModelCocharacter` (`IntegralModel/TorusCocharacterProof`), applied to the torus
     model `Z`, gives `χ₁ : 𝔾_{m,𝒪} ⟶ Z.group` with generic fibre `ν'`.
  5. `ν₀ := χ₁ ≫ (DynamicCentralizer.inclusion ℳ χ₀ …).hom`; the compatibility square
     `generic_comm` of this model morphism shows `ℳ.genericCocharacter ν₀ = ν' ≫ centralizerHom
     = ν`.

## Implemented proof of the theorem

Let `φ : ℳ.Hom 𝒢 m`. The generic group `G` and the special fibre of `𝒢.group` are connected
reductive (first auxiliary results); `G` is affine and `m` is a monomorphism (part of the
hypothesis that `m` represents `Z_G(ν ≫ m)`).

- **Centrality.** `Dynamic.centralizer_eq_comap_of_mono` identifies `Z_M(ν)` with the pullback
  along `m` of `Z_G(ν ≫ m)`, which is the image of `m`; so every point of `M` centralizes `ν`.
- **Integral cocharacter.** `exists_genericCocharacter_eq_of_central` gives `ν₀` with
  `ℳ.genericCocharacter ν₀ = ν`. Put `χ := ν₀ ≫ φ.hom`, a cocharacter of `𝒢.group`; the square
  `φ.generic_comm` gives `𝒢.genericCocharacter χ = ν ≫ m`.
- **Part 1.** `cellIwasawa` (`IntegralModel/IwasawaCellDynamic`) writes `g = q · k` with
  `k ∈ 𝒢(𝒪)` and `q` in the image of `cellParabolicHom χ`, which represents
  `P_G(𝒢.genericCocharacter χ) = P_G(ν ≫ m)` (`isRepresentedBy_cellParabolicHom`). For the
  limit map of `Dynamic/LimitMap`, `Dynamic.limit_mem_centralizer` puts `ℓ := lim q` in
  `Z_G(ν ≫ m)(F)`, the image of `m`, so `ℓ = m(x)` for some `x ∈ M(F)`; and
  `Dynamic.mul_inv_limit_mem_unipotent` gives `u := q · ℓ⁻¹ ∈ U_G(ν ≫ m)(F)`. Then
  `g = u · m(x) · k`.
- **Part 2.** By `𝒢(𝒪) ∩ M(F) = ℳ(𝒪)` it suffices that `m(x) ∈ 𝒢(𝒪)`. The point `m(x)` lies in
  `Z_G(ν ≫ m)(F)` (the image of `m`), and `u ∈ U_G(ν ≫ m)(F)` with `u · m(x) ∈ 𝒢(𝒪)`; since
  `ν ≫ m` is the generic fibre of the integral cocharacter `χ`,
  `mem_integralPoints_of_unipotent_mul` (`IntegralModel/DynamicLimitIntegrality`) gives
  `m(x) ∈ 𝒢(𝒪)`.

## Provenance and route

This is an internal composition of the Library results named above; the mathematical sources
are those cited with the statement (Cartier, Corvallis 1979, §3.5; Waldspurger, Math. Ann. 343
(2009), §4.3; Conrad, *Reductive group schemes*, §4.1). The statement's page sketches the
extension of `ν` through the centre of `ℳ`. The implemented proof does not use the centre: it
extends `ν` through the torus `Z_ℳ(χ₀)` over `𝒪`, the centralizer of a cocharacter whose
special centralizer is a torus. A central cocharacter of `M` factors through the centralizer of
any cocharacter of `M`, so it factors through the generic fibre of this torus, and cocharacters
of a torus over `𝒪` extend from the generic fibre (`torusModelCocharacter`). The rest follows
the sketch: Part 1 is the Iwasawa covering for the dynamic parabolic of an integral cocharacter
followed by the Levi decomposition `P_G(ν)(F) = U_G(ν)(F) Z_G(ν)(F)` given by the limit map,
and Part 2 is the integrality of the limit of an integral orbit map.
