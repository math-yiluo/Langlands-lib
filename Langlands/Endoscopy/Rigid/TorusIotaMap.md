# The map `ι : Ȳ_{+,tor} → H¹(u → W, Z → S)` for tori

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), §4.6, proof of Theorem 4.8. For a class
`y ∈ Ȳ_{+,tor}` Kaletha chooses a representative `ȳ ∈ Ȳ`, a finite Galois extension `E/F`
splitting `S` and a multiple `n` with `n ȳ` in the image of `Y`, and sends `y` to the class of
the rigid cocycle obtained from `λ ∈ Y` with `q(λ) = n ȳ` and a cochain splitting the image of
the section cocycle `ξ_s` in `Maps(Γ_{E/F}, Kˣ)/Kˣ`. The module makes these choices explicit
as a structure, proves that the class does not depend on them, and defines `ι` by choosing
one. Here `Y = X_*(S)`, `Ȳ = X_*(S̄)` for the object `[Z → S]` with quotient `q : S → S̄`,
`Γ = Gal(K/F)`, and a level `(E/F, n)` is a `Level F K`.

The module builds on `Langlands.Endoscopy.Rigid.TorusClassIndependence` (independence of the
class of `levelCocycle` from the splitting, from the representative and from the level:
`levelCocycle_eq_of_splitting`, `levelCocycle_eq_of_sub`, `levelCocycle_transition`), on
`Langlands.Endoscopy.Rigid.TorusRigidCocycle` (`UExtension.SectionDatum`,
`D.IsLevelSplitting`, `levelCocycle`, `sectionCocycle_mul`) and on
`Langlands.Endoscopy.Rigid.TorusObjectMultiple` (`TorusObject.IsValid.latticeMap_injective`).

## Helpers on lattices and levels

- `isLevelNormZero_nsmul`, `isLevelNormZero_add`: the condition `N_{E/F} λ = 0`
  (`IsLevelNormZero`) is stable under multiples and sums.
- `isLevelNormZero_of_mem_span`: if `Gal(K/E)` acts trivially on `Y`, then `N_{E/F}` kills the
  augmentation submodule `I Y`, spanned by the `τ m - m`.
- `isLevelNormZero_of_le`: for levels `i ≤ j` and `λ` fixed by the group of `i`,
  `N_{E/F} λ = 0` implies `N_{E'/F} λ = 0`, because every fibre of `Γ_{E'/F} → Γ_{E/F}` has
  the same number of elements (`MonoidHom.card_fiber_eq_of_mem_range`).
- `order_div_smul`: for `i ≤ j`, `(m/n) • (n • v) = m • v`, where `n`, `m` are the orders.
- `augmentationImage_eq_map`: `I_q Ȳ = q(I Y)`.
- `exists_nsmul_mem_augmentationImage`: a torsion class of `Ȳ_+ = Ȳ / I_q Ȳ` has a
  representative multiple `k ȳ ∈ I_q Ȳ` with `k > 0`.
- `exists_openNormalSubgroup_fixing`: for a torus `U` there is an open normal subgroup of `Γ`
  acting trivially on `X_*(U)` (from a finite Galois splitting field,
  `LocalDuality.NormalizerCocycleLift.exists_finiteGalois_torusAction_eq`).
- `boundedLevel N k`: the level `(E/F, [E : F] k)` whose group is the open normal subgroup
  `N = Gal(K/E)`; `boundedLevel_order` records its order.
- `levelHom_add_order_zsmul`: `Ψ_{λ + n m} = Ψ_λ` on `u` at a level of order `n`, since the
  evaluation of `n m` is trivial (`levelEval_order_zsmul_eq_one`); `levelHom_congr` transports
  `levelHom` along an equality of elements.
- `levelCocycle_congr_lam`: `levelCocycle` transported along an equality `λ = λ'`.
- `levelCocycle_mk_add`: at a fixed level and splitting, the class of `levelCocycle` for
  `λ₁ + λ₂` is the product of the classes for `λ₁` and `λ₂` (`sectionCocycle_mul`, with
  `Ψ_{λ₁+λ₂} = Ψ_{λ₁} Ψ_{λ₂}` from `levelEval_add`).

## The data

`IotaDatum D X y`, for a section datum `D` of `W` (`UExtension.SectionDatum`), an object `X`
of `𝒯` and `y ∈ Ȳ_{+,tor}`, consists of

- a level `level = (E/F, n)` whose group `Gal(K/E)` acts trivially on `Y` (`fixed`),
- a representative `ybar` of `y` (`mk_ybar`),
- an element `mu ∈ Y` with `N_{E/F} μ = 0` (`normZero`) and `q([E : F] μ) = n ȳ`
  (`latticeMap_eq`),
- a locally constant `splitting : Γ → Maps(Γ_{E/F}, Kˣ)` with `D.IsLevelSplitting`.

The element used for the cocycle is `lam = [E : F] μ` (`IotaDatum.lam`). Taking `λ` of this
form, rather than any `λ` with `q(λ) = n ȳ` and `N_{E/F} λ = 0`, is what makes the class
independent of the splitting: two splittings differ by a cochain with values in `Kˣ` modulo
the constants, and `Ψ_λ` of such a cochain is a coboundary when `λ` is divisible by `[E : F]`
(`levelCocycle_eq_of_splitting`).

- `IotaDatum.cocycle hX`: the rigid cocycle `x · s(σ) ↦ Ψ_λ(x) Ψ_λ(α(σ))` of the datum
  (`levelCocycle` at the datum's level, with `α` the splitting); `IotaDatum.levelHom_mem`
  checks that `Ψ_λ` maps `u` into `Z(K)`.
- `IotaDatum.toClass hX`: its class in `H¹(u → W, Z → S)` (`SchemeRigidH1 W X.z`).

## Independence of the choices

- `IotaDatum.toClass_eq_levelCocycle`: the class of a datum at level `i` equals the class of
  `levelCocycle` at any higher level `l ≥ i`, with `λ' = (m/n) λ` (`m`, `n` the orders) and any
  locally constant level splitting at `l`. Proof: `levelCocycle_transition` moves the cocycle
  to `l` with the splitting pulled back along the transition maps, and
  `levelCocycle_eq_of_splitting` replaces that splitting by the given one.
- `IotaDatum.exists_sub_eq`: two data for `y` have representatives differing by `q(m)` with
  `m ∈ I Y`.
- `IotaDatum.toClass_eq` (well-definedness): any two data for `y` give the same class. Both are
  moved to the common level `i ⊔ i'` (`Level.sup`) with one splitting there (which exists by the
  hypothesis `hspl`); the two scaled elements of `Y` then differ by `N • m`, with `N` the
  order of `i ⊔ i'` and `m ∈ I Y`, checked after applying the injective map `q` on
  cocharacters; and
  `levelCocycle_eq_of_sub` identifies the two classes.
- `exists_iotaDatum`: every representative `ȳ` of `y` is part of a datum whose level lies below
  any given open normal subgroup `H`. The level is `boundedLevel (H ⊓ N₁ ⊓ N₂) k`, with
  `N₁`, `N₂` fixing `Y` and `Ȳ`, and `k > 0` with `k ȳ ∈ I_q Ȳ = q(I Y)`, say
  `k ȳ = q(λ₀)`; then `μ = λ₀`, and `N_{E/F} μ = 0` holds because `q` is injective and
  `N_{E/F}` kills `I_q Ȳ` (`norm_eq_zero_of_mem`) and `Ȳ` is torsion free.
  `nonempty_iotaDatum` is the case `H = Γ`.

## The map

- `iotaMap D hspl X hX : Ȳ_{+,tor} → H¹(u → W, Z → S)` is the class of a chosen datum. It
  depends on a section datum `D` and on the hypothesis `hspl` that every level has a locally
  constant level splitting for `D`; for a canonical extension `W` both are provided in
  `Langlands.Endoscopy.Rigid.TorusLevelSplitting` (`UExtension.IsCanonical.exists_sectionDatum`,
  `exists_isLevelSplitting_of_isFundamentalCocycle`) once a fundamental cocycle exists at
  each level.
- `iotaMap_eq`: `iotaMap` is the class of every datum for `y` (by `IotaDatum.toClass_eq`).

The properties of `iotaMap` asked for in `IsKalethaTorusFamily` are proved in
`Langlands.Endoscopy.Rigid.TorusIotaProperties`.
