# The split component of a twisted Levi subgroup

This module constructs the torus `A_M̃` of a twisted Levi subgroup `M̃` (Waldspurger 2009, §2.1).
In Waldspurger's text it is the largest split torus in the centre of `M` fixed by the twisting
automorphism. Here it is characterized through its cocharacters: they are the `δ`-fixed central
cocharacters of `M` (fields `fixed`, `central` and `factor` below). The module packages `A_M̃` with the properties used by `LeviTorusData` in
`Langlands.Endoscopy.Weighted.CentralizerArrangementInputs`. It works with
`TwistedLeviModel B U m` over a nonarchimedean local field `F`, with Levi inclusion `m : M ⟶ G`,
twisting automorphisms `δ : G ≅ G` and `δ_M : M ≅ M` with `m ≫ δ = δ_M ≫ m`, and the action
`θ = T.leviAction` of `δ_M` on `M(F)`.

## Main definitions and results

* `TwistedSplitComponent T` is a structure. It holds a split torus `torus` and a homomorphism
  `fM : torus → M`, subject to these conditions:
  * `central`: `fM` is central in `M`;
  * `fixed`: `fM ≫ m ≫ δ = fM ≫ m`;
  * `centralizer`: the centralizer of `fM ≫ m` in `G` (`torusCentralizer`) is represented
    by `m`;
  * `injective`: restriction along `fM` (`restrictCharacter`) is injective on the `θ`-fixed
    rational characters `fixedCharacters M θ`;
  * `finiteIndex`: for every character `ψ` of the torus, some positive multiple `n • ψ` is the
    restriction of a `θ`-fixed character of `M`;
  * `factor`: every central cocharacter `ν : 𝔾_m → M` with `ν ≫ m ≫ δ = ν ≫ m` factors as
    `groupHom c ≫ fM` for a cocharacter `c` of the torus.

  The field `factor` and the field `fixed` together identify the cocharacters of `A_M̃` with the
  `δ`-fixed central cocharacters of `M`.
* `TwistedSplitComponent.toLeviTorusData` turns such a structure into a
  `LeviTorusData i m δ θ`. It takes a torus `i : A₀ → G` and a homomorphism
  `f : A_M̃ → A₀` with `groupHom f ≫ i = fM ≫ m`.
* `TwistedLeviModel.nonempty_twistedSplitComponent` (with `[IsAffineHom M.X.hom]`) proves
  `Nonempty (TwistedSplitComponent T)`.

## Supporting results

* `TwistedLeviModel.exists_pow_comp_eq`: some positive power `δ ^ n` fixes every homomorphism
  `χ : H → G` whose points commute with those of `M`.
  * `TwistedLeviModel.comp_δ_eq_comp_θ` gives the main step: on such `χ`, the
    automorphism `δ` agrees with the finite-order pinned automorphism `θ` of the
    `PinnedTwistCorrection`.
  * Over the maximal unramified extension, `δ` and `θ` differ by the inner automorphism of a
    point of the pinning torus, and that point lies in `M` (`comp_innerIso_hom_eq_self`,
    `commute_baseChange_map`).
  * Base change to that extension is injective on homomorphisms
    (`CompleteLocalDeformation.baseChange_map_injective`).
* `exists_fixed_cocharacter_of_periodic`: suppose an automorphism `α` of a connected reductive
  group preserves a relative parabolic subgroup `P` and a relative Levi subgroup `L` of `P`.
  Suppose also that some positive power `α ^ n` fixes every cocharacter whose dynamic
  centralizer is `L`. Then some `α`-fixed cocharacter has dynamic centralizer `L`.
  * Start from a cocharacter `ψ` with parabolic `P` and centralizer `L`. Its iterates
    under `α` form a periodic orbit of such cocharacters.
  * Each iterate is a cocharacter of one maximal split torus inside `L`, and the sum of one
    period is the required cocharacter (`centralizer_sum_le`, `le_centralizer_sum`).
* `TwistedLeviModel.exists_fixed_cocharacter`: there is a `δ`-fixed cocharacter
  `χ : 𝔾_m → G` with `Dynamic.centralizer χ = range m`. It applies the previous result to the
  generic fibres of the integral parabolic and Levi subgroups.
* `TwistedLeviModel.isConnectedReductive_ambient` and `TwistedLeviModel.isConnectedReductive_levi`:
  `G` and `M` are connected reductive, because each is the generic fibre of a reductive integral
  model (`isConnectedReductive_algebraMap`, transported along the generic-fibre isomorphism).
* `TwistedLeviModel.isClosedSubgroup_hom` shows that `m` is a closed subgroup. Over `F`, `m` is
  the composite of the inverse generic-fibre isomorphism of `M` with the generic fibres of the
  closed immersions `L → P → G`; the base changes of a Levi subgroup and of a parabolic subgroup
  are closed subgroups. `TwistedLeviModel.mono_hom` deduces that `m` is a monomorphism.
* `TwistedLeviModel.comp_pow_eq`: `m ≫ δ ^ k = δ_M ^ k ≫ m`.
* `eq_zero_of_comp_fixed`: let `d` be an endomorphism of a split torus `A` whose iterates
  `e r` satisfy `e N = 1` for some `N > 0`. Let `R` be a split subtorus of `A` whose
  cocharacters include every `d`-fixed cocharacter. A character `ρ` of `A` with `d ≫ ρ = ρ` and
  `R.hom ≫ ρ = 0` is zero.
* Consequences of the fields of `TwistedSplitComponent`, for a structure `S`:
  * `fM_comp_δM`: `S.fM ≫ δ_M = S.fM`. This follows from `fixed`, `m ≫ δ = δ_M ≫ m` and the
    fact that `m` is a monomorphism.
  * `exists_cocharacter_of_comp_δM`: a central cocharacter `ν` of `M` with `ν ≫ δ_M = ν` is
    `groupHom c ≫ S.fM` for a cocharacter `c` of `A_M̃`. This is `factor`, after rewriting
    `ν ≫ m ≫ δ` as `ν ≫ δ_M ≫ m`.
  * `exists_cocharacter_centralizer`: some cocharacter `c` of `A_M̃` satisfies
    `Dynamic.centralizer (groupHom c ≫ S.fM ≫ m) = range m`. The `δ`-fixed cocharacter `χ₀`
    of `exists_fixed_cocharacter` factors through `m` as a central cocharacter of `M`
    (`IsRepresentedBy.liftOfLE`, `isCentral_of_range_le_centralizer`). By `factor` it is
    `groupHom c ≫ S.fM`, so `groupHom c ≫ S.fM ≫ m = χ₀`.
* Small helpers: `eq_of_comp_eq_of_mono` (cancellation of a monomorphism),
  `rationalCharacterEval_characterRestrict`, and `rationalCharacters_ext_of_isSplitTorus` (over a
  nonarchimedean local field, characters of a split torus are determined by their values at
  rational points).

## Proof of `nonempty_twistedSplitComponent`

1. `M` is connected reductive, because it is the generic fibre of a reductive integral model.
   Take a split component `j : A_M → M` (`splitComponentStatement`). Restriction of characters
   along `j` is injective with image of finite index (`characterRestriction`).
2. Let `d : A_M → A_M` be the restriction of `δ_M`, with `groupHom d ≫ j = j ≫ δ_M`
   (`IsSplitComponent.automorphismRestriction`). Let `e r` be its iterates. Then
   `groupHom (e r) ≫ j = j ≫ δ_M ^ r`.
3. Apply `exists_pow_comp_eq` to `j ≫ m`, which commutes with `M` because `j` is central.
   Together with `comp_pow_eq` and the fact that `m` is a monomorphism, this gives
   `j ≫ δ_M ^ N = j` for some `N > 0`. Since `j` is a monomorphism, `e N = 1`.
4. The `d`-fixed cocharacters form the kernel of `ν ↦ ν ≫ (d - 1)` on `X_*(A_M)`. This kernel
   has a linear retraction (`exists_retraction_ker`). So it is the cocharacter lattice of a
   split subtorus `R` of `A_M` with a retraction (`IsSplitTorus.splitSubtorusRetract`). Then
   `R.hom ≫ d = R.hom`, by comparing cocharacters. The torus is `A_M̃ := R`, with
   `fM := groupHom R.hom ≫ j`.
5. The field `central` holds because `j` is central, and `fixed` follows from
   `R.hom ≫ d = R.hom` and `m ≫ δ = δ_M ≫ m`.
6. Proof of `factor`. A central cocharacter `ν` of `M` factors through `j` as `g`
   (`IsSplitComponent.exists_factor`).
   * If `ν ≫ m` is `δ`-fixed, then `g ≫ d = g`, by cancelling the monomorphisms `j` and `m`.
   * So `g` is a `d`-fixed cocharacter, and it lifts to `R` (`exists_cocharacter`).
7. Proof of `centralizer`. The range of `m` centralizes `fM ≫ m` because `fM` is central.
   For the converse:
   * Take the `δ`-fixed cocharacter `χ₀` with centralizer `M` (`exists_fixed_cocharacter`).
   * It factors through `m` as a central cocharacter `ν` of `M`
     (`IsRepresentedBy.liftOfLE`, `isCentral_of_range_le_centralizer`).
   * By `factor`, `ν = groupHom c ≫ fM`. So anything that centralizes `fM ≫ m` also centralizes
     `χ₀`, and therefore lies in `M` (`torusCentralizer_gm_eq_dynamicCentralizer`).
8. A `θ`-fixed character `χ` of `M` restricts to a `d`-fixed character of `A_M`. This is checked
   on rational points (`rationalCharacters_ext_of_isSplitTorus`), using
   `θ = rationalPoints.map δ_M`.
9. Proof of `injective`. Suppose two `θ`-fixed characters agree on `A_M̃`.
   * The difference of their restrictions to `A_M` is `d`-fixed and vanishes on `R`.
   * So it is zero by `eq_zero_of_comp_fixed`.
   * The two characters are then equal, by injectivity of restriction along `j`.
10. Proof of `finiteIndex`. Let `ψ` be a character of `A_M̃`, and extend it to
    `ψ' = R.retraction ≫ ψ` on `A_M`.
    * Some multiple `n₁ • ψ'`, with `n₁` the index, is the restriction of a character `χ₁`
      of `M` (`AddSubgroup.nsmul_index_mem`).
    * Injectivity along `j` and `j ≫ δ_M ^ N = j` give `χ₁ ∘ δ_M ^ N = χ₁`. So
      `χ₂ = Σ_{r<N} χ₁ ∘ δ_M ^ r` is `δ_M`-invariant, hence `θ`-fixed.
    * Since `fM ≫ δ_M ^ r = fM`, the restriction of `χ₂` to `A_M̃` is `(N * n₁) • ψ`.

## Use

`TwistedRootDatumStatement` asks for a `LeviTorusData i m δ θ` whose real cocharacter space is a
flat of the relative root arrangement of a torus `A₀`.
* `toLeviTorusData` provides the `LeviTorusData` once `A_M̃` maps compatibly to `A₀`.
* The field `factor` supplies the hypothesis on central cocharacters in
  `exists_rootFlat_eq_range` (module `Langlands.Endoscopy.Weighted.TwistedRootFlat`).
* `fM_comp_δM`, `exists_cocharacter_of_comp_δM` and `exists_cocharacter_centralizer` state the
  same properties in terms of `δ_M` and of a single cocharacter of `A_M̃`.
