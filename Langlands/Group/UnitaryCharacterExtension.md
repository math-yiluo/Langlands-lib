# Extension of unitary characters

This module proves that unitary characters of commutative groups extend from subgroups, and
the variant with prescribed values used to choose a cocentre character in the adjoint
comparison of unramified principal series.

## Declarations

- `exists_circle_extension`: for a commutative group `D`, a subgroup `H` and a homomorphism
  `φ : H →* Circle`, there is `ψ : D →* Circle` with `ψ h = φ h` for all `h : H`.
- `toCircle`: a homomorphism to `ℂˣ` whose values have norm one, read as a homomorphism to
  `Circle`; `coe_toCircle` records its values.
- `exists_unitary_extension`: let `D` be commutative, `c : K →* D`, `s : Z →* D`, and
  `θ : Z →* ℂˣ` unitary with `θ z = 1` whenever `s z` lies in the range of `c`. Then there is a
  unitary `ξ : D →* ℂˣ` with `ξ ∘ c = 1` and `ξ ∘ s = θ`.

## Proofs

The circle group is divisible, so it is an injective abelian group by Baer's criterion; this
is Mathlib's injectivity of divisible groups in `Mathlib.Algebra.Category.Grp.Injective`.
`exists_circle_extension` transports `φ` to the additive circle `AddCircle 1` along
`AddCircle.homeomorphCircle`, extends the additive homomorphism from `Additive H` to
`Additive D` by injectivity, and transports back.

For `exists_unitary_extension`, the map `π : K × Z →* D`, `(x, z) ↦ c x · s z`, is a
homomorphism because `D` is commutative. The character `(x, z) ↦ θ z` of `K × Z` vanishes on
the kernel of `π`: if `c x · s z = 1` then `s z = c x⁻¹` lies in the range of `c`. It therefore
factors through the range of `π`, a subgroup of `D`, and `exists_circle_extension` extends that
factor to all of `D`. The extension is trivial on `c x = π (x, 1)` and equals `θ z` at
`s z = π (1, z)`.
