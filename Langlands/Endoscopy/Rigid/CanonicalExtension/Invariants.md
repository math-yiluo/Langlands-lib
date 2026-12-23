# Algebra of `2`-cocycles and of their invariants

These are elementary facts about the multiplicative `2`-cocycles of
`Langlands.Endoscopy.Rigid.Gerbe` (`IsTwoCocycle`, `IsTwoCoboundary`, in the inhomogeneous
convention `σ c(τ, ρ) · c(σ, τρ) = c(σ, τ) · c(στ, ρ)`) and about the predicate
`HasInvariant inv f q`. That predicate says that `f : Γ × Γ → Kˣ` is the cochain of a
cocycle of the units module whose class has invariant `q`. They are the standard
manipulations of cocycles (Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, I §2).

## Cocycles

- `GerbeCocycles` supplies `IsTwoCocycle.mul` and `IsTwoCocycle.inv` for products and
  inverses of cocycles with values in a commutative group.
- `IsTwoCocycle.map_hom`: the image of a `2`-cocycle under an equivariant homomorphism is a
  `2`-cocycle.
- `isTwoCocycle_coboundary`: for a discrete module `A` on which every orbit map `σ ↦ σ x` is
  locally constant, the coboundary `(σ, τ) ↦ σ b(τ) · b(στ)⁻¹ · b(σ)` of a locally constant
  `b : Γ → A` is a locally constant `2`-cocycle. Local constancy comes from the joint
  continuity of the action `Γ × A → A`, and the cocycle identity is a computation in the
  abelian group `A`.
- `IsTwoCoboundary.isTwoCocycle`: hence every `2`-coboundary is a `2`-cocycle.

## Cochains of cocycles

- `cocycleFunction_add`, `cocycleFunction_zero`, `cocycleFunction_neg`: the cochain
  `cocycleFunction A c` of a cocycle `c` of a smooth representation is additive in `c`.

## Invariants

The lemmas below take as hypothesis `hadd` the additivity `inv (x + y) = inv x + inv y` of
the map `inv : H²(Γ, Kˣ) → ℚ/ℤ`.

- `HasInvariant.congr`: `HasInvariant` depends only on the values of `f`.
- `hasInvariant_one_of_map_add`: the constant cochain `1` has invariant `0`.
- `HasInvariant.mul`: if `f` has invariant `q` and `g` has invariant `q'`, then the pointwise
  product `f g` has invariant `q + q'`, witnessed by the sum of the cocycles.
- `HasInvariant.inv'`: the pointwise inverse of `f` has invariant `-q`.
- `HasInvariant.pow`: the pointwise `b`-th power of `f` has invariant `b • q`.
