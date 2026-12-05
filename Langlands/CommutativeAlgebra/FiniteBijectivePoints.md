# Finite maps that are bijective on rational points of a normal domain

Module `Langlands.CommutativeAlgebra.FiniteBijectivePoints`, namespace
`Langlands.CommutativeAlgebra.FiniteBijectivePoints`. Throughout, `k` is an
algebraically closed field. A `k`-point of a `k`-algebra `R` is a `k`-algebra map
`R →ₐ[k] k`. The module uses the Nullstellensatz lemmas
`exists_algHom_ker_eq` and `eq_zero_of_forall_algHom` of
`Langlands.GroupScheme.KostantRosenlicht.Points`. The first says that every
maximal ideal of a finite-type `k`-algebra is the kernel of a `k`-point. The
second says that an element of a reduced finite-type `k`-algebra that vanishes
at every `k`-point is zero.

## Results

- `exists_algHom_comp_eq f hf hint χ` (lying over for points). Let `f : R →ₐ[k] S`
  be injective and integral, with `S` of finite type over `k`. Then every
  `k`-point `χ` of `R` is `ψ.comp f` for some `k`-point `ψ` of `S`. The kernel of
  `χ` is a maximal ideal. Mathlib's `Ideal.exists_ideal_over_maximal_of_isIntegral`
  gives a maximal ideal `Q` of `S` over it, and `Q` is the kernel of a `k`-point
  `ψ`. For `r : R`, the element `r - χ r` lies in the kernel of `χ`, so its image
  lies in `Q`, and therefore `ψ (f r) = χ r`.

- `bijective_algebraMap_of_bijective_points` (main result). Let `k` have
  characteristic zero. Let `A` be a domain that is integrally closed and of finite
  type over `k`. Let `B` be a reduced `k`-algebra that is a finite `A`-module, with
  `IsScalarTower k A B`. Suppose that restriction along `A → B` is a bijection from
  the `k`-points of `B` to the `k`-points of `A`. Then `algebraMap A B` is
  bijective.

Geometrically: a finite morphism from a reduced scheme onto the spectrum of a
normal domain of finite type over `k`, in characteristic zero, is an isomorphism
when it is bijective on `k`-points.

## Proof of the main result

Write `φ : A → B` for the structure map. Then `B` is of finite type over `k`
(`Algebra.FiniteType.trans`) and integral over `A`. Distinct `k`-points of `B`
have distinct restrictions to `A`.

1. *`φ` is injective.* If `φ a = 0`, every `k`-point of `A` is the restriction of a
   `k`-point `ψ` of `B`, so it sends `a` to `ψ (φ a) = 0`. Since `A` is reduced,
   `a = 0`.

2. *`B` is a domain.* First, let `c : B` be such that no nonzero element of `A`
   maps into the ideal `cB`. Then `A → B/cB` is injective and integral. Every
   `k`-point `χ` of `B` then vanishes at `c`. Indeed, lying over gives a `k`-point
   `ψ` of `B/cB` with the same restriction to `A` as `χ`. By injectivity on
   points, `χ` is `ψ` composed with the quotient map, so `χ c = 0`. Since `B` is
   reduced, `c = 0`. Now let `b₁ b₂ = 0`. If both ideals `φ⁻¹(b₁B)` and
   `φ⁻¹(b₂B)` were nonzero, they would contain nonzero `a₁` and `a₂` with
   `φ (a₁ a₂) ∈ b₁ b₂ B = 0`. Then `a₁ a₂ = 0` by step 1, which is impossible in
   the domain `A`. So one of them is zero, and the first observation gives
   `b₁ = 0` or `b₂ = 0`.

3. *`φ` is surjective.* Let `b : B` and let `μ` be the minimal polynomial of `b`
   over `A`. It is monic. Since `A` is integrally closed, it is irreducible, it
   stays irreducible over the fraction field `K` of `A`, and it divides every
   polynomial over `A` that vanishes at `b` (`minpoly.isIntegrallyClosed_dvd`).
   Suppose that `deg μ ≥ 2`. Over `K`, which has characteristic zero, the
   irreducible `μ` is separable, so the resultant `δ = Res(μ, μ')` is nonzero.
   Mathlib's `exists_mul_add_mul_eq_C_resultant` gives `p μ + q μ' = δ` in
   `A[X]`. Some `k`-point `χ` of `A` has `χ δ ≠ 0`, since `A` is reduced. The image
   of `μ` under `χ` is then separable of the same degree `≥ 2`, so it has two
   distinct roots `r₁ ≠ r₂` in `k`. The map `A[X]/(μ) → B`, `X ↦ b`, is injective
   (by the divisibility property of `μ`) and integral. Lying over, applied to the
   `k`-points `A[X]/(μ) → k` extending `χ` with `X ↦ rᵢ`, gives `k`-points `ψᵢ`
   of `B` with `ψᵢ` restricting to `χ` on `A` and `ψᵢ b = rᵢ`. They have the same
   restriction to `A`, so `ψ₁ = ψ₂`, which contradicts `r₁ ≠ r₂`. Hence `μ` has
   degree one, `μ = X + c` with `c` in `A`, and `b = φ (-c)`.

## Provenance

The main result is a special case of Zariski's Main Theorem: a finite morphism
onto a normal variety that is birational is an isomorphism. In characteristic
zero, a finite morphism that is bijective on closed points has separable
generic degree one, so it is birational onto its image. The Lean proof does not
go through birationality. It is the direct argument above, with the minimal
polynomial and the resultant, and transcribes no source proof.
