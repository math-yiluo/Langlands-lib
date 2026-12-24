# Injectivity of `ι : Ȳ_{+,tor} → H¹(u → W, Z → S)` for tori

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), §4.6, proof of Theorem 4.8 (the five-lemma
argument comparing the inflation–restriction sequence of `H¹(u → W, Z → S)` with
`0 → (Y_Γ)_tor → Ȳ_{+,tor} → Ȳ_{+,tor}/(Y_Γ)_tor`).

The module proves that the map `iotaMap D hspl X hX` of `Langlands.Endoscopy.Rigid.TorusIotaMap`
is injective, under one hypothesis on the torus `X.S`: a cocharacter whose evaluation is trivial
on all `n`-th roots of unity of `K` is divisible by `n` in `Y = X_*(X.S)`. The proof uses the
Tate–Nakayama isomorphism `exists_isTateNakayamaMap`
(`Langlands.Endoscopy.Rigid.TorusTateNakayama.TateNakayamaMap`), fundamental cocycles
`exists_isFundamentalCocycle` (`Langlands.Endoscopy.Rigid.TorusTateNakayama.FundamentalCocycle`),
the comparison `exists_isLevelSplitting_of_isFundamentalCocycle` of
`Langlands.Endoscopy.Rigid.TorusLevelSplitting`, the injectivity of inflation
`inflation_injective` and the properties `iotaMap_add`, `iotaMap_lifts` of
`Langlands.Endoscopy.Rigid.TorusIotaProperties`.

The section `Coinvariants` needs no assumption on `F` and `K`; the section `Injective` assumes
`[IsSepClosure F K] [CharZero F]`, as `iotaMap` does.

## Coinvariants

- `mem_span_of_coinvariants_mk_eq_zero`: an element `m ∈ Y` with trivial class in the
  coinvariants `Y_Γ` lies in the augmentation submodule `I Y`, the `ℤ`-span of the elements
  `τ v - v`.

## Elements coming from `Y`

In this section `y ∈ Ȳ_{+,tor}` is the image of `λ ∈ Y`, i.e. the class of `q(λ)` in
`Ȳ_+ = Ȳ / I_q Ȳ` equals `y`.

- `iotaMap_inflation`: for a level `i = (E/F, n)` whose group `Gal(K/E)` fixes `Y` and a
  fundamental cocycle `c` at `i` (`IsFundamentalCocycle inv i c`), `ι(y)` is the inflation
  (`schemeInflation`) of a class of `H¹(Γ, S(K))` represented by a locally constant cocycle with
  values the Tate–Nakayama cochain `tateNakayamaCochain i c λ`. The class `ι(y)` is computed
  from the `IotaDatum` at the level `(E/F, [E : F])` with representative `q(λ)`, element
  `μ = λ` (its norm `N_{E/F} λ` vanishes because the class of `λ` is torsion, by
  `isLevelNormZero_of_mem_span`) and a level splitting `α` with `α^{[E:F]} = y_c`
  (`exists_isLevelSplitting_of_isFundamentalCocycle`). At this level `Ψ_{[E:F]λ}` is trivial
  on `u`, so the rigid cocycle of the datum is `x · s(σ) ↦ Ψ_λ(α(σ))^{[E:F]}`, which is
  `tateNakayamaCochain i c λ` (`levelEval_fundamentalMaps`); `sectionCocycle_eq_inflation`
  (`Langlands.Endoscopy.Rigid.TorusRigidCocycle`) identifies its class with an inflated one.
- `coinvariants_mk_mem_torsion`: the class of `λ` in `Y_Γ` is torsion. (Some multiple `k y` is
  zero, so `k q(λ) ∈ I_q Ȳ = q(I Y)` by `augmentationImage_eq_map`, and `q` is injective on
  `Y`.)
- `iotaMap_eq_inflation_symm`: for a Tate–Nakayama isomorphism
  `d : H¹(Γ, S(K)) ≃ (Y_Γ)_tor` (`IsTateNakayamaMap inv X.S d`), `ι(y)` is the inflation of
  `d⁻¹[λ]`. This combines `iotaMap_inflation` with the defining property of `d` at a level fixing
  `Y`.
- `iotaMap_zero`: `ι(0) = 1` (from `iotaMap_add`).

## Injectivity

- `iotaMap_injective`: if, for every `n ≥ 1` and every `λ ∈ Y`, triviality of `λ(x)` for all
  `x ∈ K^×` with `x^n = 1` implies `λ ∈ nY` (hypothesis `hB`), then `ι` is injective.

  By additivity it suffices that `ι(y) = 1` implies `y = 0`. Choose a representative `ȳ` of
  `y` and a level `i = (E/F, n)` fixing `ȳ` with `N_{E/F} ȳ = 0` and `n ȳ = q(λ)`
  (`exists_lift_level`). By `iotaMap_lifts` the restriction of the trivial cocycle, which
  represents `ι(y) = 1`, corresponds to `ȳ` at `i`: it factors through `u_{E/F,n}(K)` as a
  homomorphism `ψ` with `ψ(δ(x)) = λ(x)` for `x ∈ μ_n` and `q(λ) = n ȳ`. As the restriction
  is trivial, `λ(x) = 1` for all `x ∈ μ_n`, and `hB` gives `λ = n m`. Then `n q(m) = n ȳ`,
  so `q(m) = ȳ` because multiplication by `n` on `Ȳ` is injective (`ylat_smul_injective`);
  thus `y` is the image of `m`, and
  `iotaMap_eq_inflation_symm` writes `1 = ι(y)` as the inflation of `d⁻¹[m]`. Inflation and
  `d⁻¹` are injective, so `[m] = 0` in `Y_Γ`, `m ∈ I Y`
  (`mem_span_of_coinvariants_mk_eq_zero`), `ȳ = q(m) ∈ I_q Ȳ` and `y = 0`.
