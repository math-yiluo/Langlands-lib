# Realizations of Hecke characters with coefficients in a topological field

Module `Langlands.Galois.HeckeCharacterCoefficientRealization`. It relates Hecke characters of a
number field `K` to continuous characters of `Gal(K̄/K)` with values in a topological field `C`,
compared through a ring homomorphism `j : ℂ → C`. It is used with `C = ℚ̄_ℓ` (`PadicAlgCl ℓ`) and
an identification `ℂ ≅ ℚ̄_ℓ`, as in Henniart (2001, §5.10).

## Finite order implies algebraic

`Langlands.Global.Harris.isAlgebraic_of_hasFiniteOrder`: a Hecke character of finite order of a
totally complex field is algebraic (`Harris.IsAlgebraic`) with infinity type `0`. Let `χ ^ m = 1`
with `m > 0`. Every archimedean idele `x` of a totally complex field is an `m`-th power `y ^ m`:
take an `m`-th root at each complex place through
`InfinitePlace.Completion.ringEquivComplexOfIsComplex`. Then
`χ_∞(x) = χ_∞(y) ^ m = 1`.

## The realization predicate

`IsCoefficientRealization j χ ρ` for `ρ : Gal(K̄/K) →ₜ* Cˣ` states that, at almost every finite
place `v`:

- `χ` is unramified at `v`;
- `ρ` is trivial on the image of the local inertia group at `v`;
- `ρ` maps every geometric Frobenius lift at `v` to `j (χ_v(ϖ))`, for every uniformizer `ϖ` of
  `K_v`.

## Realizations from compatible `λ`-adic families

- `mapCoefficients f hf ψ` composes a `λ`-adic character `ψ` with a continuous ring
  homomorphism `f : L_λ → C` (`mapCoefficients_apply`).
- `IsCoefficientRealization.of_lambdaAdic`: if `ψ` is a compatible `λ`-adic realization of `χ`
  with respect to `ι : L → ℂ` (`IsCompatibleLambdaAdicRealization`), and `f` is compatible with
  `j` on `L` (`f (λ-embedding x) = j (ι x)`), then `mapCoefficients f hf (ψ λ)` realizes `χ`
  through `j`. It holds at the places outside the exceptional set of the family whose residue
  characteristic differs from that of `λ`. At such a place `v` the family supplies a common
  coefficient `a : L` and a uniformizer `ϖ₀` with `ι a = χ_v(ϖ₀)`, and the value of `ψ λ` at a
  geometric Frobenius lift is the image of `a` in `L_λ`. After `f`, the Frobenius value is
  `f (λ-embedding a) = j (ι a) = j (χ_v(ϖ₀))`. Since `χ` is unramified at `v`, it takes the same
  value at every uniformizer (`HeckeCharacter.finiteComponent_eq_of_valued_eq`).
- `IsCoefficientRealization.of_lambdaAdic_normComp`: for a finite extension `F'/K` and a
  closure embedding `θ`, the composite with `restrictionAlongClosure θ` realizes the norm
  pullback `χ ∘ N_{F'/K}`. This is `isCompatibleLambdaAdicRealization_normComp` of
  `Langlands.Galois.LambdaAdicNormPullback`, followed by `of_lambdaAdic`.

## Existence

`exists_coefficientRealization`: for an algebraic Hecke character `χ` of a totally complex field
`K`, a prime `ℓ` and `ιℓ : ℂ ≃+* ℚ̄_ℓ`, there is `ρ : Gal(K̄/K) →ₜ* ℚ̄_ℓˣ` realizing `χ` through
`ιℓ`. For every finite extension `F'` and closure embedding `θ`, the composite
`ρ ∘ restrictionAlongClosure θ` realizes `χ ∘ N_{F'/K}`. The compatible family comes from
`algebraicHeckeLambdaAdicRealization`. The coefficient embedding comes from
`exists_compatibleCoefficientCompletionEmbedding` applied to `ιℓ⁻¹` and `ι`.

## Rigidity

- `IsCoefficientRealization.eq_one` (Chebotarev): a continuous character into a Hausdorff field
  that realizes the trivial Hecke character is trivial. Outside a finite set `S`, it is `1` on
  every conjugate of every geometric Frobenius lift. The set where `ρ = 1` is closed, and these
  conjugates are dense (`absoluteGeometricFrobeniusDensity`).
- `IsCoefficientRealization.heckeCharacter_eq_one`: if `j` is injective and the trivial
  character realizes `χ`, then `χ = 1`. By injectivity `χ_v(ϖ) = 1` at every uniformizer outside a
  finite set, and `ideleClass_hom_ext_of_uniformizers_t2` concludes.
