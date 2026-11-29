# Transfer of matrix coefficients between two presentations of a constituent

The module `Langlands.Representation.Archimedean.RealLanglandsDominanceTransfer` compares the
matrix coefficients of an irreducible `(𝔤, K)`-module `V` of `GL_n(ℝ)` that is presented in two
ways: as a quotient `q : W → V` of a `(𝔤, K)`-stable subspace `W` of the `O(n)`-finite standard
module `X(ds)`, and as a quotient `p : X(es) → V` of the standard module of `es`. Everything is
in the namespace `Langlands.Archimedean.RealLanglandsDominance`. The results are derived; they
are the matrix-coefficient form of the observation that a `K`-finite functional on `V` pulls
back along both presentations.

## Equivariant projections

`exists_equivariant_projection`: if a representation `ρ` of a group `K` is semisimple as a
module over the group algebra `ℂ[K]`, every subrepresentation `S` has a `K`-equivariant linear
projection `P` onto it (`P v ∈ S`, `P v = v` on `S`, `P (ρ k v) = ρ k (P v)`). The proof takes a
complement of `S` in the semisimple `ℂ[K]`-module `ρ.asModule` (`exists_isCompl`) and the
projection along it, a `ℂ[K]`-linear map, transported back to `V`.

## Finite functionals on the standard module

`pairDual ds` is the pairing `⟨u, h⟩ = ∫_{O(n)} u(κ) h(κ) dκ` of the `O(n)`-finite dual
principal series `Y(ds)` (`DualSpace n ds`) with `X(ds)` (`StdSpace n ds`), built from
`intPairing`. `pairDual_equivariant` says that it intertwines the right translation action on
`Y(ds)` with the dual of `realStandardRep n ds`; this is the invariance of the Haar measure of
`O(n)` (`integral_translate_mul`).

`exists_dualSpace_of_isFiniteVector`: every `O(n)`-finite linear functional `Λ` on `X(ds)` is a
pairing, `Λ h = ∫_{O(n)} u(κ) h(κ) dκ` for some `u ∈ Y(ds)`. The image of `pairDual ds` is a
subrepresentation of the dual consisting of finite vectors, and it separates the points of
`X(ds)` because a nonzero function of the principal series has a nonzero pairing with some
function of the dual principal series (`exists_integral_mul_ne_zero`). Since `X(ds)` is an
admissible, `O(n)`-semisimple representation, `KFiniteDual.mem_of_separating` places every
finite functional in that image.

## The transfer

`dualPull p hp` is the map `μ ↦ μ ∘ p` from the dual of `V` to the dual of `X(es)`, an
intertwiner of the dual representations when `p` is an intertwiner (`dualPull_apply`).

`exists_transfer`: let `q : W → V` be a `(𝔤, K)`-subquotient map (`IsGKSubquotientMap`), let
`p : X(es) → V` be a surjective intertwiner (`IsRealStandardIntertwiner`), let `z ∈ Y(es)`
annihilate `ker p` under the pairing, and let `h₀ ∈ X(es)`. Then there are `u ∈ Y(ds)` and
`w ∈ W` with

`∫_{O(n)} u(κ g) w(κ) dκ = ∫_{O(n)} z(κ g) h₀(κ) dκ` for every `g ∈ GL_n(ℝ)`.

The proof:

1. Since `z` kills `ker p`, the formula `ℓ (p x) = ⟨z, x⟩` defines a functional `ℓ` on `V`,
   computed through a linear section of `p`.
2. `ℓ` is an `O(n)`-finite vector of the dual of `V`: its pull-back `dualPull p hp ℓ` is the
   finite functional `⟨z, ·⟩`, and `dualPull p hp` is injective because `p` is surjective
   (`FiniteVectors.isFiniteVector_map_iff`).
3. `X(ds)` is semisimple over `ℂ[O(n)]` (`KFiniteDual.isSemisimpleModule`), so
   `exists_equivariant_projection` gives an equivariant projection `P` onto `W`. The functional
   `ℓ ∘ q ∘ P` on `X(ds)` is then a finite functional, the image of `ℓ` under an intertwiner,
   and `exists_dualSpace_of_isFiniteVector` writes it as the pairing with some `u ∈ Y(ds)`. On
   `W` this pairing is `ℓ ∘ q`.
4. Choose `w ∈ W` with `q w = p h₀`. On the pairs `(w', x')` with `w' ∈ W`, `x' ∈ X(es)` and
   `q w' = p x'`, a relation stable under `O(n)` and under the real Lie algebra because `q` and
   `p` are `(𝔤, K)`-maps, the two pairings agree at the identity:
   `⟨u, w'⟩ = ℓ (q w') = ℓ (p x') = ⟨z, x'⟩`.
   `RealReverseTransfer.matrixCoefficient_eq_of_rel`, which rests on the real analyticity of
   matrix coefficients of the principal series, propagates the equality from the identity to
   all of `GL_n(ℝ)`. Evaluated at `g⁻¹`, the resulting identity has the integrands
   `w(κ g⁻¹) u(κ)` and `h₀(κ g⁻¹) z(κ)`; `RealReverseTransfer.integral_mul_inv_swap`, a change
   of variables using the `K`-invariance of the integral of modulus-equivariant functions,
   brings both to the stated form.
