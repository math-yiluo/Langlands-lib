# `Langlands.Endoscopy.Rigid.CorrespondsUnique`

The homomorphism `φ : u → S(K)` attached by Kaletha's map (4.2) to an element `ȳ ∈ Ȳ` at a
level `(E/F, n)` is unique (T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of
Math. 184 (2016), §4.1, the isomorphisms (3.3) and (4.1)), for the predicate `CorrespondsAt` of
`Langlands.Endoscopy.Rigid.TateNakayama`. In Kaletha's text the map
`Ȳ/Y → Hom(u_{E/F,n}, Z)^Γ` is defined as a composite of isomorphisms, so uniqueness is
implicit there; here it is proved for `K`-points.

`CorrespondsAt q i ȳ φ` says that `φ = ψ ∘ (u → u_{E/F,n})` for a homomorphism `ψ` with
`ψ(δ_e(x)) = λ(x)` for `x ∈ μ_n(K)`, where `λ ∈ Y = X_*(S)` satisfies `q_* λ = n ȳ`.

## Contents

[Evaluation at finite levels](TorusLevelEvaluation.md) gives `cocharacterHom`,
its formulas for multiplication, one and zero, and naturality under `q`.
The subtraction formula here uses the same evaluation.

- `cocharacterEval_mul`, `cocharacterEval_one`, `cocharacterEval_sub`, `cocharacterEval_zero`
  and `cocharacterHom`: the evaluation `x ↦ λ(x) ∈ S(K)` of a cocharacter at `x ∈ Kˣ`
  is a homomorphism in `x` and additive in `λ`.
- `affinePointsTarget_cocharacterEval`: `q(λ(x)) = (q_* λ)(x)`, from the naturality of the
  coefficient evaluation of `Langlands.GroupScheme.TorusPointsTensorGalois`
  (`coefficientEvaluation_tmul`, `GaloisPointComparison.baseChangeCoeffEquiv_map`).
- `units_hom_eq_one`: a homomorphism from `Kˣ` to a group with values in a finite subgroup `H`
  is trivial when `K` is separably closed of characteristic `0`: every `x ∈ Kˣ` is an
  `|H|`-th power.
- `deltaR`, `levelDelta_eq`: the map `Γ_{E/F} → μ_n(K)` supported at the identity with value
  `x`, whose class in `u_{E/F,n}(K)` is `levelDelta i x`.
- `levelU_mk_eq_prod`: every element of `u_{E/F,n}(K)`, the class of `f : Γ_{E/F} → μ_n(K)`, is
  the product over `a ∈ Γ_{E/F}` of the translates `ā · δ_e(ā⁻¹(f(a)))` (with `ā` the chosen
  representative of `a` in `Γ`), for the twisted Galois action `levelRAction` of
  `Langlands.Endoscopy.Rigid.Gerbe`. Auxiliary: `inv_smul_eq_one_iff`, `LevelMaps.prod_apply`,
  `units_map_aut_inv_apply`.
- `correspondsAt_unique`: let `K` be separably closed of characteristic `0`, `q : S → S̄`, and
  `H ⊆ S(K)` a finite subgroup containing the kernel of `q` on `K`-points. If `φ₁`, `φ₂` are
  Galois-equivariant homomorphisms `u → S(K)` with `CorrespondsAt q i ȳ φ₁` and
  `CorrespondsAt q i ȳ φ₂` at the same level `i` and the same `ȳ`, then `φ₁ = φ₂`.

## Proof of `correspondsAt_unique`

Write `φₖ = ψₖ ∘ (u → u_{E/F,n})` with cocharacters `λₖ`, `q_* λₖ = n ȳ`.

1. `λ₁(x) = λ₂(x)` for all `x ∈ Kˣ`: `(λ₁ - λ₂)(x)` lies in the kernel of `q` because
   `q_*(λ₁ - λ₂) = 0` (`affinePointsTarget_cocharacterEval`), hence in `H`, so the
   homomorphism `x ↦ (λ₁ - λ₂)(x)` is trivial (`units_hom_eq_one`).
2. The `ψₖ` are Galois-equivariant, because the `φₖ` are and the projection
   `u(K) → u_{E/F,n}(K)` is surjective (`LevelSurjective.levelProj_surjective` of
   `Langlands.Endoscopy.Rigid.LevelSurjective`).
3. By `levelU_mk_eq_prod`, `ψₖ` is determined by its values `ψₖ(δ_e(x)) = λₖ(x)` and by
   equivariance; with step 1, `ψ₁ = ψ₂`, hence `φ₁ = φ₂`.
