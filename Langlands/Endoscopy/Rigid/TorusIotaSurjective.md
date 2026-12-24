# Surjectivity of `ι : Ȳ_{+,tor} → H¹(u → W, Z → S)` for tori

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), §4.6, proof of Theorem 4.8 (the five-lemma
argument comparing the inflation–restriction sequence
`H¹(Γ, S) → H¹(u → W, Z → S) → Hom(u, Z)^Γ → H²(Γ, S)` with
`(Y_Γ)_tor → Ȳ_{+,tor} → Ȳ_{+,tor}/(Y_Γ)_tor`), and Lemma 3.3 (a rigid cocycle splits the
image of `ξ_s`).

The module proves that the map `iotaMap D hspl X hX` of `Langlands.Endoscopy.Rigid.TorusIotaMap`
is surjective, under two hypotheses on the tori of `X`, stated as the arguments `hA` and `hB`
of `iotaMap_surjective`:

- (`hA`, for `X.S`) every Galois-equivariant homomorphism `ψ : u_{E/F,n}(K) → S(K)` at a level
  `i = (E/F, n)` is given on the diagonal by a cocharacter: there are `λ, ν ∈ Y` with
  `ψ(δ(x)) = λ(x)` for all `x ∈ μ_n` and `∑_{b ∈ Γ_{E/F}} b λ = n ν`;
- (`hB`, for `X.Sbar`) a cocharacter `λ̄` of `S̄` with `λ̄(x) = 1` for all `x ∈ μ_n` lies in
  `n Ȳ`.

Besides `Langlands.Endoscopy.Rigid.TorusIotaInjective` (`iotaMap_eq_inflation_symm`,
`coinvariants_mk_mem_torsion`, `mem_span_of_coinvariants_mk_eq_zero`) it uses the degree-zero
Tate–Nakayama lemma `Level.exists_eq_sum_of_isTwoCoboundary`
(`Langlands.Endoscopy.Rigid.TorusTateNakayama.DegreeZero`), the uniqueness `levelDelta_ext`
(`Langlands.Endoscopy.Rigid.LevelDeltaExt`) and `correspondsAt_unique`
(`Langlands.Endoscopy.Rigid.CorrespondsUnique`), and `restriction_eq_one_iff` (exactness of
inflation–restriction at `H¹(u → W, Z → S)`).

## Descent of the evaluation to `u_{E/F,n}`

The sections `Descent` and `Restriction` assume `[IsGalois F K]`.

- `levelEvalUOfNorm i λ ν hsum`: for `∑_{b ∈ Γ_{E/F}} b λ = n ν` (`hsum`), the evaluation
  `Ψ_λ(f) = ∏_b (b λ)(f(b))` on `Maps(Γ_{E/F}, K^×)` with `f^n` constant kills the constant
  maps `x ∈ μ_n`, where it equals `(n ν)(x) = 1`, and so descends to a homomorphism
  `u_{E/F,n}(K) → S(K)`. Its values: `levelEvalUOfNorm_mk` (on classes, `rfl`) and
  `levelEvalUOfNorm_levelDelta` (`δ(x) ↦ λ(x)` when `Gal(K/E)` fixes `λ`).
- `smul_levelEvalUOfNorm`: the descended evaluation is Galois-equivariant when `Gal(K/E)` fixes
  `λ`.
- `eq_levelEvalUOfNorm`: an equivariant `ψ : u_{E/F,n}(K) → S(K)` with `ψ(δ(x)) = λ(x)` on
  `μ_n` equals the descended evaluation (by `levelDelta_ext`).
- `sum_torusAction_smul_out`: for `λ` fixed by `Gal(K/E)`, the norm `∑_b b λ` is fixed by `Γ`.
- `card_smul_mem_span`: if `∑_b b λ = 0`, then `[E : F] λ = -∑_b (b λ - λ)` lies in `I Y`.

## Torsion in `Ȳ_+`

- `ybarPlus_mk_mem_torsion_of_smul_mem`: if `k ȳ = q(m)` with `k ≠ 0` and `m ∈ I Y`, the class of `ȳ` in
  `Ȳ_+` is torsion.
- `ybarPlus_mk_latticeMap_mem_torsion`: if the class of `λ` in `Y_Γ` is torsion, so is the class
  of `q(λ)` in `Ȳ_+`.

## The restriction of a rigid cocycle on `ξ_s`

- `restrictCocycle_ξ`: for a rigid cocycle `z` of `W` and the section `s` of the datum `D`,
  `z(ξ_s(σ, τ)) = σ z(s τ) · z(s(στ))⁻¹ · z(s σ)`.
- `levelEvalUOfNorm_levelProj_ξ`: let `α` be a level splitting at `i = (E/F, n)` with
  `α^n = y_c` for a `2`-cocycle `c` (`fundamentalMaps i c`), `λ` fixed by `Gal(K/E)` and
  `∑_b b λ = n ν`. Then
  `Ψ_λ(ξ_s(σ, τ)) = σ Ψ_λ(α τ) · Ψ_λ(α(στ))⁻¹ · Ψ_λ(α σ) · ν(c(σ, τ))⁻¹`.
  The splitting condition writes `σ α(τ) α(στ)⁻¹ α(σ)` as the image of `ξ_s(σ, τ)` times a
  constant map `c'`; raising to the `n`-th power and comparing with the coboundary of `y_c`
  (`fundamentalMaps_coboundary`) identifies `c'^n` with `c(σ, τ)`, and `Ψ_λ` of the constant map
  `c'` is `(n ν)(c') = ν(c(σ, τ))`.

## Surjectivity

- `iotaMap_surjective`: under `hA` and `hB`, `ι` is surjective.

  Let `h` be a class with rigid representative `z`, and `φ` its restriction to `u`. By
  `isAlgebraicHom_restrictCocycle`, `φ` factors through some level; enlarge it to a level
  `i = (E/F, n)` whose group fixes `Y` and `Ȳ` (`exists_openNormalSubgroup_fixing`), with `φ`
  factoring as an equivariant `ψ : u_{E/F,n}(K) → S(K)`. Hypothesis `hA` gives `λ, ν ∈ Y` with
  `ψ(δ(x)) = λ(x)` and `∑_b b λ = n ν`, and `ψ` is the descended evaluation
  (`eq_levelEvalUOfNorm`). Since `φ` takes values in `Z(K) = ker(q)`, `q(λ)(x) = 1` on `μ_n`,
  and `hB` gives `q(λ) = n ȳ` for some `ȳ ∈ Ȳ`.

  Take a fundamental cocycle `c` at `i` and a level splitting `α` with `α^n = y_c`
  (`exists_isFundamentalCocycle`, `exists_isLevelSplitting_of_isFundamentalCocycle`). Comparing
  `restrictCocycle_ξ` with `levelEvalUOfNorm_levelProj_ξ` shows that
  `(σ, τ) ↦ ν(c(σ, τ))` is the coboundary of the locally constant cochain
  `σ ↦ Ψ_λ(α σ) · z(s σ)⁻¹`. The element `ν` is `Γ`-fixed, since `n σν = σ ∑_b b λ = n ν`
  (`sum_torusAction_smul_out`), so the degree-zero lemma gives `y' ∈ Y` with `ν = ∑_b b y'`.
  Put `λ' = λ - n y'` and `ȳ' = ȳ - q(y')`: then `∑_b b λ' = 0`, `q(λ') = n ȳ'`, and the class
  `y₁` of `ȳ'` in `Ȳ_+` is torsion (`card_smul_mem_span`, `ybarPlus_mk_mem_torsion_of_smul_mem`). The
  restriction of `ι(y₁)` corresponds to `ȳ'` at `i` (`iotaMap_lifts`), and so does `φ`, through
  the same `ψ`, since `ψ(δ(x)) = λ(x) = λ'(x) · y'(x^n) = λ'(x)` for `x ∈ μ_n`; by
  `correspondsAt_unique` the two restrictions agree. Hence `h ι(y₁)⁻¹` restricts trivially and is
  the inflation of a class of `H¹(Γ, S(K))` (`restriction_eq_one_iff`). By the Tate–Nakayama
  isomorphism `d` (`exists_isTateNakayamaMap`) that class is `d⁻¹[m]` for some `m` with torsion
  class in `Y_Γ`; the class `y₂` of `q(m)` is torsion (`ybarPlus_mk_latticeMap_mem_torsion`)
  and `ι(y₂)` is the same inflation (`iotaMap_eq_inflation_symm`). So
  `h = ι(y₁) ι(y₂) = ι(y₁ + y₂)` (`iotaMap_add`).
