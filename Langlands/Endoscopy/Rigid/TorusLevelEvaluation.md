# Evaluating cocharacters on the finite levels of `u`

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), §3.1 (the groups `R_{E/F}[n]`, `u_{E/F,n}`, the
transition maps (3.2), the elements `δ_e(x)` and the isomorphism (3.3)) and §4.6 (the
homomorphism `u → S` attached to `ȳ ∈ Ȳ` in the proof of Theorem 4.8); the author's errata
(`kaletha-errata-addenda-2024`, §3) write that homomorphism as
`φ(γ) = ∏_{a ∈ Γ_{E/F}} (n a λ̄)(γ(a))`.

The module builds on `Langlands.Endoscopy.Rigid.TateNakayama` (the lattice `Ylat F K S = X_*(S)`
with its Galois action `LocalDuality.torusAction`, `latticeMap`, `cocharacterEval`, `levelDelta`,
`CorrespondsAt`) and `Langlands.Endoscopy.Rigid.Gerbe` (levels, `LevelMaps`, `levelR`, `LevelU`,
`transitionMaps`, `transitionU`, `U`, `levelProj`). Everything here is derived: the
definitions are Kaletha's maps written for the Library's carriers, and the theorems are their
elementary properties.

## Cocharacter evaluation

`cocharacterEval λ x = λ(x) ∈ S(K)` for `λ ∈ X_*(S)` and `x ∈ Kˣ` is the coefficient evaluation
`Kˣ ⊗ X_*(S) → S(K)` at `x ⊗ λ`.

- `cocharacterEval_def` unfolds it. `cocharacterEval_mul`, `_one`, `_pow`, `_zpow`, `_inv` and
  `_prod` show it is multiplicative in `x`; `cocharacterEval_add`, `_zero`, `_nsmul`, `_zsmul`,
  `_neg` and `_sum` show it is additive in `λ`. `cocharacterHom λ : Kˣ →* S(K)` and
  `cocharacterEvalAt x : X_*(S) →+ Additive S(K)` are the two homomorphisms.
  `cocharacterEval_eq_one_of_pow`: `(nλ)(x) = 1` when `x^n = 1`.
- `smul_cocharacterEval`: `σ(λ(x)) = (σλ)(σx)`, from
  `TorusPointsTensorGalois.coefficientEvaluation_galois_tmul`.
- `latticeMap_apply`: `latticeMap f λ = λ ≫ f_K`.
- `affinePointsTarget_cocharacterEval`: `f(λ(x)) = (f ∘ λ)(x)` for a homomorphism `f : S → S'`
  (the coefficient-point comparison `GaloisPointComparison.baseChangeCoeffEquiv_map`).
- `latticeMap_torusAction`: `latticeMap f` is Galois equivariant
  (`transportCocharacter_naturality`).

## The evaluation on a level

Fix a level `i = (E/F, n)`, so `Γ_{E/F} = i.Quot` and `Gal(K/E) = i.subgroup`.

- `IsLevelFixed i λ`: `λ` is fixed by `Gal(K/E)`. Then `τ λ` depends only on the class of `τ` in
  `Γ_{E/F}` (`torusAction_out_mk`), and `torusAction_out_smul` and `torusAction_out_quotMap`
  are the two ways of using this with the chosen representatives `Quotient.out`.
- `levelEval i λ : Maps(Γ_{E/F}, Kˣ) →* S(K)`, `f ↦ ∏_{b ∈ Γ_{E/F}} (b λ)(f(b))`, where `b λ`
  means `Quotient.out b` acting on `λ`. This is the map on `K`-points of the homomorphism
  `R_{E/F} 𝔾_m → S` adjoint to `λ`. `levelEvalTerm i λ f b = (b λ)(f(b))` is one factor and
  `levelEval_apply`, `levelEval_eq_prod` unfold the definition.
- `levelEval_const`: on the constant map `c` the value is `(∑_b b λ)(c)`. So with
  `IsLevelNormZero i λ` (that is, `∑_b b λ = 0`) it is `1` (`levelEval_const_eq_one`).
- `levelEval_single`: for `λ` fixed by `Gal(K/E)`, the map with value `x` at the identity and `1`
  elsewhere goes to `λ(x)`.
- `smul_levelEval`: for `λ` fixed by `Gal(K/E)`, `levelEval i λ` is Galois equivariant for
  Kaletha's action `(σ f)(τ) = σ(f(σ⁻¹ τ))` on `Maps(Γ_{E/F}, Kˣ)`. The proof reindexes the
  product by `b ↦ σ b` (`smul_levelEvalTerm`, with `smul_prod_affinePoints` for the action on a
  finite product).
- `levelEval_transitionMaps`: for levels `(E/F, n) ≤ (E'/F, m)` and `λ` fixed by `Gal(K/E)`,
  composing with Kaletha's transition map (3.2), `(p f)(a) = ∏_{b ↦ a} f(b)^{m/n}`, gives
  `levelEval (E/F,n) λ (p f) = levelEval (E'/F,m) ((m/n) λ) f`. The proof regroups the product
  over `Γ_{E'/F}` along the fibres of `Γ_{E'/F} → Γ_{E/F}`.
- `affinePointsTarget_levelEval`: naturality in the torus,
  `f(levelEval i λ g) = levelEval i (latticeMap f λ) g`.

## Descent to `u_{E/F,n}` and to `u`

- `levelEvalR` restricts `levelEval` to `R_{E/F}[n](K)`. For `IsLevelNormZero i λ` it kills the
  diagonal `μ_n`, so it descends to `levelEvalU i λ : u_{E/F,n}(K) →* S(K)` (`levelEvalU_mk`).
- `levelEvalU_levelDelta`: `levelEvalU i λ (δ_e(x)) = λ(x)` for `λ` fixed by `Gal(K/E)`.
- `smul_levelEvalU`: Galois equivariance on `u_{E/F,n}(K)`.
- `levelEvalU_transitionU`: compatibility with the transition maps `u_{E'/F,m} → u_{E/F,n}`.
- `levelHom i λ = levelEvalU i λ ∘ levelProj i : u(K) →* S(K)`. It is Galois equivariant
  (`smul_levelHom`) and does not depend on the level: `levelHom_transition` gives
  `levelHom (E'/F,m) ((m/n) λ) = levelHom (E/F,n) λ`.
- `correspondsAt_levelHom`: if `ȳ ∈ Ȳ` is fixed by `Gal(K/E)` with `∑_τ τ ȳ = 0`, and
  `λ ∈ X_*(S)` is fixed by `Gal(K/E)` with `∑_b b λ = 0` and `q(λ) = n ȳ`, then `levelHom i λ`
  corresponds to `ȳ` at the level `i` in the sense of `CorrespondsAt`. This is Kaletha's
  identification of `ȳ` with a homomorphism `u → S` through (4.1) and (3.3).
