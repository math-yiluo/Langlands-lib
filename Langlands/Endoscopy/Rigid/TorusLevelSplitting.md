# Level splittings attached to a fundamental cocycle

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), §3.1 (the canonical class `ξ` through the pairings
`inv(a N_{E/F}(ξ)) = -a/n` and Theorem 3.1), §4.3 (the Tate–Nakayama cochain `c ∪ λ`) and §4.6,
proof of Theorem 4.8 (the cochain splitting the image of `ξ_s` in `Maps(Γ_{E/F}, Kˣ)/Kˣ`). The
module constructs that cochain so that its `n`-th power is the cochain `y_c` of a fundamental
cocycle `c`; then the evaluation `Ψ_λ` turns it into `c ∪ λ`.

The module builds on `Langlands.Endoscopy.Rigid.TorusRigidCocycle` (`UExtension.SectionDatum`,
`D.IsLevelSplitting`, `levelEval`), on `levelSecondCohomology`
(`Langlands.Endoscopy.Rigid.LevelSecondCohomology`), on the cocycle dictionary of
`Langlands.Endoscopy.Rigid.LevelCocycles` (`hasInvariant_zero_of_isTwoCoboundary`,
`hasInvariant_one`), on `IsLocalInvariant.map_add` (`Langlands.Endoscopy.Rigid.ArchimedeanGalois`)
and on `exists_pow_eq_of_isSepClosed` and `charZero_of_isLocalInvariant`
(`Langlands.Endoscopy.Rigid.LevelVanishing`).

## Generic facts

- `isLocallyConstant_smul_prod`: for a locally constant `b` and locally constant orbit maps
  `σ ↦ σ • m`, the map `(σ, τ) ↦ σ • b(τ)` is locally constant.
- `TorusLevelSplitting.isTwoCocycle_coboundary`: the coboundary `σ b(τ) · b(στ)⁻¹ · b(σ)` of a locally constant
  `b` is a `2`-cocycle (`IsTwoCocycle`).
- `isTwoCocycle_mul_inv`: the quotient of two `2`-cocycles is a `2`-cocycle.
- `hasInvariant_mul`, `hasInvariant_pow`: for a local invariant `inv`, the invariant of a product
  of cocycles is the sum of the invariants and that of a `k`-th power is `k` times the invariant
  (additivity of `inv`, `IsLocalInvariant.map_add`).

## Section data of canonical extensions

- `UExtension.SectionDatum.HasCanonicalClass inv D`: for every level `i = (E/F, n)` and every
  `a` with `n ∣ a [E : F]`, the cocycle `(σ, τ) ↦ (a N_{E/F})(ξ_s(σ, τ))` has invariant `-a/n`.
  This is the condition in `UExtension.IsCanonical`, stated for the section of `D`.
- `UExtension.IsCanonical.exists_sectionDatum`: a canonical extension has a section datum with
  `HasCanonicalClass`.
- `UExtension.SectionDatum.ξ_cocycle`: `σ ξ_s(τ, ρ) · ξ_s(σ, τρ) = ξ_s(σ, τ) · ξ_s(στ, ρ)`;
  `isLocallyConstant_levelProj_ξ` (the inclusion `u → W` is a closed embedding, so `ξ_s` is
  continuous) and `isTwoCocycle_levelProj_ξ`: the image of `ξ_s` in `u_{E/F,n}` is a `2`-cocycle.

## The cochain `y_c`

- `isLocallyConstant_smul_levelMaps`: the orbit maps of the Galois action on
  `Maps(Γ_{E/F}, Kˣ)` are locally constant.
- `fundamentalMaps j c σ` is `y_c(σ)(b) = c(σ, σ⁻¹ b)` for `c : Γ_{E/F} × Γ_{E/F} → Kˣ`
  (`fundamentalMaps_apply`); it factors through `Γ_{E/F}`, hence is locally constant
  (`isLocallyConstant_fundamentalMaps`).
- `fundamentalMaps_coboundary`: for a `2`-cocycle `c`, `σ y_c(τ) · y_c(στ)⁻¹ · y_c(σ)` is the
  constant map `c(σ, τ)` (the cocycle identity at `(σ, τ, (στ)⁻¹ b)`).
- `levelEval_fundamentalMaps`: for a level whose subgroup `Gal(K/E)` acts trivially on `Y`,
  `Ψ_λ(y_c(σ)) = tateNakayamaCochain j c λ σ = ∏_a (σ a λ)(c(σ, a))`, by the substitution
  `b = σ a` in `Γ_{E/F}`.

## Existence of the splitting

- `levelU_defect_cocycle`: if `ε(σ, τ) = σ α₀(τ) · α₀(στ)⁻¹ · α₀(σ) · r(σ, τ)⁻¹` has values in
  `R_{E/F}[n]` and the coboundary of `r` has values in `μ_n`, the class of `ε` in `u_{E/F,n}` is a
  `2`-cocycle.
- `hasInvariant_levelCharacter_obstruction`: with `ε` as above, `r^n = c`, `c` of invariant
  `1/[E : F]`, and `x` a cochain in `u_{E/F,n}` whose characters `a N_{E/F}` have invariants
  `-a/n`, the characters of `x · [ε]⁻¹` have invariant `0`. The character of `[ε]` is
  `∂(N_{E/F} α₀)^a · c^{-k}` with `k n = a [E : F]`, so the character of `x · [ε]⁻¹` is the
  product of a cocycle of invariant `-a/n`, a coboundary and `c^k`, of invariant `k/[E : F] = a/n`.
- `exists_isLevelSplitting_pow_eq hinv D hD j hc hcinv`: for a section datum with
  `HasCanonicalClass`, a level `j = (E/F, n)` and a `2`-cocycle `c` of `Γ_{E/F}` whose inflation
  has invariant `1/[E : F]`, there is a locally constant level splitting `α` at `j`
  (`D.IsLevelSplitting j α`) with `α(σ)^n = y_c(σ)` for all `σ`. The proof takes pointwise
  `n`-th roots `α₀` of `y_c` and `r` of `c` (`K` is separably closed of characteristic `0`). The
  defect `ε` has `n`-th power `1` by `fundamentalMaps_coboundary`. By
  `hasInvariant_levelCharacter_obstruction` and `levelSecondCohomology`, the `2`-cocycle
  `ξ_s · [ε]⁻¹` in `u_{E/F,n}` is the coboundary of a locally constant `ḡ`. With a lift `g` of `ḡ`
  to `R_{E/F}[n]`, `α = α₀ · g` is a level splitting, and `α^n = α₀^n = y_c`.
- `exists_isLevelSplitting_of_isFundamentalCocycle`: the same for a fundamental cocycle
  (`IsFundamentalCocycle inv j c`).
