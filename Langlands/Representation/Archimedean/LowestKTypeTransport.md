# Multiplicity one of the lowest `U(n)`-type along `U(n)`-equivariant maps

Module: `Langlands.Representation.Archimedean.LowestKTypeTransport`, namespace
`Langlands.Archimedean.LowestKType`.

Notation as in `LowestKTypeVector` and `LowestKTypePerm`.

## Definitions

`IsLowestVector ds σ c e f` for `f ∈ SF n ds` means `f(κ) = M(P_σ κ)` for all `κ ∈ U(n)`, where
`M = minorMonomial c e`. It is the property of the vector built by `exists_lowestVector` when
the weights of `ds ∘ σ` are the minor weights of `(c, e)`.

## Results

* `permUnitary_mul_symm`: `P_σ P_{σ⁻¹} = 1`.
* `exists_rearrange`: for `A = List.ofFn (d ∘ σ⁻¹)`, given as a list equal to it, there is an
  injective `U(n)`-equivariant linear map `Φ : SF n (List.ofFn d) → SF n A` with
  `(Φ f)(κ) = f(P_σ κ)` on `U(n)`. This is `permKMap d σ`, transported along the equality of
  lists.
* `exists_smul_of_equivariant`: let `a`, `b` be characters and `σ_a`, `σ_b` permutations with
  `a ∘ σ_a = b ∘ σ_b` and `(a (σ_a i)).weight = minorWeight c e i`. Let `f_A`, `f_B` be lowest
  vectors: `IsLowestVector (List.ofFn a) σ_a c e f_A` and
  `IsLowestVector (List.ofFn b) σ_b c e f_B`. Then every `U(n)`-equivariant linear map
  `S : SF n (List.ofFn a) → SF n (List.ofFn b)` satisfies `S f_A = α • f_B` for some `α ∈ ℂ`.

## Proof of `exists_smul_of_equivariant`

Let `d = a ∘ σ_a` and let `f₀ ∈ SF n (List.ofFn d)` restrict to `M` on `U(n)`
(`exists_minorMonomial_vector`).

1. `exists_rearrange` gives `Φ : X(d) → X(a)` with `(Φ f)(κ) = f(P_{σ_a} κ)`. Hence
   `Φ f₀ = f_A`, since both restrict to `κ ↦ M(P_{σ_a} κ)` (`SF.ext_unitary`).
2. `exists_rearrange` with `σ_b⁻¹` gives an injective `Ψ : X(b) → X(d)` with
   `(Ψ f)(κ) = f(P_{σ_b⁻¹} κ)`. Hence `Ψ f_B = f₀` by `permUnitary_mul_symm`.
3. `E = Ψ ∘ S ∘ Φ` is a `U(n)`-equivariant endomorphism of `X(d)`. The Library's
   multiplicity one theorem `ComplexLowestKType.exists_smul_of_minorMonomial` gives
   `E f₀ = α • f₀`.
4. So `Ψ(S f_A) = α • f₀ = Ψ(α • f_B)`, and `S f_A = α • f_B` by injectivity of `Ψ`.

## Provenance

The lowest `K`-type of `GL(n, F)` occurs with multiplicity one in each irreducible
`(𝔤, K)`-module: D. A. Vogan, Jr., *The unitary dual of GL(n) over an archimedean field*,
Invent. Math. 83 (1986), 449–505, Theorem 4.9, p. 459. The form proved here, for standard
modules of rearranged characters and the minor-monomial vector, is derived from the Library's
`exists_smul_of_minorMonomial`. No literature statement is claimed for it.
