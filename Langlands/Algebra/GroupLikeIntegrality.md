# Integrality of group-like elements across prime elements

Module: `Langlands.Algebra.GroupLikeIntegrality`.

## Statements

Throughout, `B` is a commutative ring and `M` a `B`-module.

- `exists_eq_smul_of_tmul_self_eq_smul`: if `M` is flat over `B`, `π ∈ B` is prime and
  `m ⊗ m = π • t` in `M ⊗[B] M`, then `m = π • m'` for some `m' ∈ M`.
- `exists_eq_pow_smul`: let `B` be a domain, `M` flat, `π` prime and
  `Δ : M →ₗ[B] M ⊗[B] M` linear. If `(π ^ n * c) • Δ g = g ⊗ g`, then `g = π ^ n • g'`
  for some `g'` with `c • Δ g' = g' ⊗ g'`.
- `exists_eq_prod_pow_smul`: the same with `π` replaced by a finite product
  `∏ i ∈ s, p i` of primes.

`Δ` is only assumed linear. In the intended application `M = D` is a flat `B`-algebra
with comultiplication `Δ`, and `d = ∏ p i` is a product of primes. An element
`f = g / d ^ n` of `D[1/d]` with `Δ f = f ⊗ f` gives `d ^ n • Δ g = g ⊗ g` in `D ⊗[B] D`,
since multiplication by `d` is injective on the flat module `D ⊗[B] D`. With `c = 1`, the
last statement then shows that `f` already lies in `D`.

## Proof

Let `I = (π)`, `Q = B ⧸ I` (a domain) and `K` the fraction field of `Q`.

1. The map `φ : M → K ⊗[B] M`, `m ↦ 1 ⊗ m`, kills `m`. Let `f` be any `K`-linear
   functional on `K ⊗[B] M` and put `g = f ∘ φ`, a `B`-linear map `M → K`. The bilinear
   map `(m, n) ↦ g m * g n` induces `L : M ⊗[B] M → K`. Then
   `L (m ⊗ m) = (g m) ^ 2`, while `L (π • t) = π · L t = 0` because `π` maps to zero in
   `K`. So `g m = 0` for every `f`. Since `K ⊗[B] M` is a vector space over `K`, this
   gives `φ m = 0` (`Module.forall_dual_apply_eq_zero_iff`).
2. `φ` factors as `M ≅ B ⊗ M → Q ⊗ M → K ⊗ M`. The last map is `ι ⊗ M` for the
   injective map `ι : Q → K`, so it is injective because `M` is flat
   (`Module.Flat.rTensor_preserves_injective_linearMap`). Hence `1 ⊗ m` vanishes in
   `Q ⊗[B] M`.
3. Tensoring the exact sequence `B --π--> B → Q → 0` with `M` stays exact
   (`rTensor_exact`). So `1 ⊗ m` is the image of some `t'` under `(π ·) ⊗ M`, and
   applying `B ⊗ M ≅ M` gives `m = π • t'`.

For `exists_eq_pow_smul`, induct on `n`. If `(π ^ (n+1) * c) • Δ g = g ⊗ g`, then `g ⊗ g`
is divisible by `π`, so `g = π • g₁` by step 1. Now
`π • π • ((π ^ n * c) • Δ g₁) = π • π • (g₁ ⊗ g₁)`. Multiplication by the nonzero element
`π` is injective on the flat module `M ⊗[B] M` over the domain `B`
(`Module.Flat.isSMulRegular_of_isRegular`), so `(π ^ n * c) • Δ g₁ = g₁ ⊗ g₁` and the
induction hypothesis applies. The product version follows by induction on the finset,
peeling off one prime at a time with `c` replaced by the power of the remaining product
times `c`.

## Origin

This lemma replaces, in the proof of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 2.4.2, the step that extends the character values of the regular
centralizer from the regular semisimple locus to the whole toral cover. The printed
proof uses normality and the simultaneous resolution. Here the needed integrality
follows directly from two facts: the coordinate algebra is flat, and each root linear
form is a prime element of the polynomial ring of the torus Lie algebra.
