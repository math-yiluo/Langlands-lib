# Shifting the exponent of a minimal principal series by a finite-dimensional module

`MinimalPrincipalSeriesShiftStatement` asserts that every minimal principal series is a
`(𝔤_ℂ, K)`-quotient of a principal series whose exponent lies deep in the positive
chamber, tensored with a finite-dimensional module. The setting:

- `R : RealReductiveGroup 𝔸 G` is a linear real reductive group of inner type, with
  `K = R.maximalCompact` and `𝔤_ℂ = R.complexLieAlgebra`;
- `P` is a minimal parabolic pair (`P.IsMinimal`);
- `d : MinimalPrincipalSeriesData P` is the data of a minimal principal series.

The statement gives the following:

- the data `d'` of a second minimal principal series for `P`. Its exponent `ν'` satisfies
  `ν' - ρ ∈ P.positiveConeTranslate 0`: `Re (ν' - ρ)(H_α) > 0` for every positive
  root `α` and every `H_α ∈ 𝔞` dual to `α` for the trace form;
- a finite-dimensional space `E = ℂⁿ` (`Fin n → ℂ`) with a representation `ρ_E` of `K`
  and a Lie algebra action `π_E` of `𝔤_ℂ`;
- a surjective linear map
  `T : harishChandraSpace R d'.frechetRepresentation ⊗ E → harishChandraSpace R d.frechetRepresentation`.

`T` intertwines the actions for every pair of Harish-Chandra module structures:
`Y : d.HarishChandraModule` on the target and `Y' : d'.HarishChandraModule` on the
source. On the source, `K` acts by `tensorKRepresentation Y'.compactAction ρ_E` and
`𝔤_ℂ` by `tensorLieAction Y'.lieAction π_E` (`k ↦ ρ'(k) ⊗ ρ_E(k)` and
`Z ↦ π'(Z) ⊗ 1 + 1 ⊗ π_E(Z)`, from the module `TensoringFunctor`). On the target the
actions are those of `Y`.

The statement records the actions of `K` and `𝔤_ℂ` on `E` and asks for no
compatibility between them. In the source `E` is a finite-dimensional
`(𝔤_ℂ, K)`-module. Finite generation uses only the Lie action on `E`: a tensor product
of a finitely generated `U(𝔤_ℂ)`-module with a finite-dimensional module is again
finitely generated.

## Source

Wallach, *Real Reductive Groups I* (1988), Proposition 5.5.5 and its proof, printed
p. 155. Wallach takes an irreducible finite-dimensional `(𝔤, K)`-module `E` whose
highest weight `λ` makes `Re (ν + λ)` positive. He takes a nonzero `y ∈ E*` killed by
`𝔫 E`, and he sets `T(f ⊗ v)(g) = f(g) y(g v)` from `I_{P,σ,ν+λ} ⊗ E` onto
`I_{P,σ,ν}`. He leaves the surjectivity to the reader.

## The construction in the Library's conventions

The Library's induced space completes the functions `F` with
`F(g m a n) = a^{-(ν+ρ)} σ(m)⁻¹ F(g)`, under left translation. Let `r = dim 𝔫` and let
`G` act on `W = ∧^r 𝔤_ℂ` through the adjoint representation. The line `∧^r 𝔫_ℂ` is
fixed by `N`. On it `a ∈ A` acts by `a^{2ρ}`, and `m ∈ M` acts by a sign `c(m)`, the
determinant of `Ad(m)` on `𝔫`; this is a sign because `M` is compact. Let `y` span
this line, and let `G` act on the dual `E₁ = W*` by the contragredient
representation. For `e ∈ E₁` the function `g ↦ ⟨π_{E₁}(g)⁻¹ e, y⟩ = e(Ad(g) y)`
transforms on the right under `man` by `c(m) a^{2ρ}`. The formula

  `T(F ⊗ e)(g) = ⟨π_{E₁}(g)⁻¹ e, y⟩ · F(g)`

therefore maps the induced space of `(c σ, ν + 2ρ)` tensored with `E₁` to that of
`(σ, ν)`. It commutes with left translations. Replacing `E₁` and `y` by their `m`-th
tensor powers shifts the exponent by `2mρ` and the inducing representation to `c^m σ`. Since `ρ` is strictly positive on the
positive roots, `ν' = ν + 2mρ` lies in the required region for large `m`.

Surjectivity is checked on `K`. Fix a `K`-invariant inner product on `E` and an
orthonormal basis `(e_i)`. For a `K`-finite target vector `f`, the functions
`F_i(k) = conj ⟨π_E(k)⁻¹ e_i, y⟩ · f(k)` on `K` extend to `K`-finite vectors of the
source. Write `ℓ_y` for evaluation at `y` on `E`. Since `π_E(k)⁻¹` is unitary,
`Σ_i |⟨π_E(k)⁻¹ e_i, y⟩|² = ‖ℓ_y‖²`, and so `T(Σ_i F_i ⊗ e_i) = ‖ℓ_y‖² f`.

This file states the theorem and does not prove it.
