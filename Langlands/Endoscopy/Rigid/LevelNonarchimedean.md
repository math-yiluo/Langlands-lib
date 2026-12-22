# `H²(Γ, u_{E/F,n})` over a nonarchimedean local field

This file proves the nonarchimedean case of the computation of `H²(Γ, u_{E/F,n})` in
Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.1,
proof of Theorem 3.1: for a nonarchimedean local field `F` of characteristic `0` with separable
closure `K`, and a level `i = (N, n)` with `E = K^N` and `d = gcd(n, [E : F])`,

- a locally constant `2`-cocycle `c : Γ × Γ → u_{E/F,n}(K)` is a coboundary exactly when every
  push-forward `a · N_{E/F} ∘ c` (`levelCharacter`) has invariant `0`;
- every `q ∈ ℚ/ℤ` with `d q = 0` is the invariant of `(n/d) · N_{E/F} ∘ c` for some locally
  constant `2`-cocycle `c`.

These are the two conjuncts of `LevelSecondCohomologyStatement` for the nonarchimedean local
invariant `invariant F K`. The Lean proof follows Kaletha's argument: local Tate duality for the
finite module `u_{E/F,n}` together with the description of its Galois-equivariant characters.
The conventions for cocycles, coboundaries and invariants are those of
`Langlands.Endoscopy.Rigid.LevelCocycles`; the characters, the Cartier dual and the cup product
with `H⁰` are those of `Langlands.Endoscopy.Rigid.LevelCartierDual`.

## The Tate pairing of a cocycle

`F` is a nonarchimedean local field (`IsNonarchimedeanLocalField`), `K` is a separable closure
of `F`, and `A` is a finite commutative group with a distributive action of `Γ = Gal(K/F)` such
that `mulRep A` is smooth.

- `tatePairing_cohomologyπ_cocycleOfFun`: for a locally constant `2`-cocycle `c : Γ × Γ → A` and
  a class `y ∈ H⁰(Γ, Hom(A, Kˣ))`, the Tate pairing `tatePairing` (for `2 + 0 = 2`) of the class
  of `c` with `y` is the invariant `invariant F K` of the class of the push-forward `χ_y ∘ c`,
  where `χ_y` is the character of the invariant element of `y` (`zeroIso`). The Tate pairing is
  `invariant F K` of the cup product (`tatePairing_apply`), which
  `cupPairing_cohomologyπ_cocycleOfFun` computes.
- `tatePairing_cohomologyπ_cocycleOfFun_of_eq`: the same formula with the invariant element of
  `y` given in advance.

## The coboundary criterion

`isTwoCoboundary_iff_forall_hasInvariant` (for `F` of characteristic `0`): a locally constant
`2`-cocycle `c : Γ × Γ → A` with values in a finite smooth module is a coboundary exactly when,
for every equivariant character `χ : A →* Kˣ`, the cocycle `χ ∘ c` has invariant `0`.

- If `c` is a coboundary, so is `χ ∘ c` (`IsTwoCoboundary.map`), and its invariant is `0`.
- Conversely, by `isTwoCoboundary_iff` it suffices that the class of `c` in `H²(Γ, A)` vanishes.
  Since `F` has characteristic `0`, `#A` is invertible in `F`, and local Tate duality
  (`tatePairing_bijective` with `r = 2`, `s = 0`) makes `H²(Γ, A) → Hom(H⁰(Γ, Hom(A, Kˣ)), ℚ/ℤ)`
  injective. By `tatePairing_cohomologyπ_cocycleOfFun` the image of the class of `c` is
  `y ↦ inv [χ_y ∘ c]`, which is `0` by hypothesis.

## The finite levels

For a level `i` of `K/F`:

- `levelCharacter_mk_levelRDelta`: `a · N_{E/F}` takes the value `y^a` at the class of
  `levelRDelta i τ y hy`, the function on `Γ/N` with value `y` at `τ` and `1` elsewhere.
- `isTwoCoboundary_iff_levelCharacter` (first conjunct): combine
  `isTwoCoboundary_iff_forall_hasInvariant` with the classification of the equivariant
  characters of `u_{E/F,n}(K)` as the `a · N_{E/F}` (`exists_eq_levelCharacter`, in
  `Langlands.Endoscopy.Rigid.ClassMap.Characters`) and their equivariance
  (`levelCharacter_smul`).
- `exists_hasInvariant_levelCharacter` (second conjunct): let `y₀ ∈ H⁰(Γ, Hom(u_{E/F,n}, Kˣ))`
  be the class of the generator `χ₀ = (n/d) · N_{E/F}`.
  1. `k y₀ = 0` exactly when `χ₀^k` is trivial. Since `χ₀^d` is trivial (its value at `[f]` is
     `∏_τ f(τ)^n = 1`), `d y₀ = 0`.
  2. If `k y₀ = 0`, evaluating `χ₀^k` at `levelRDelta i 1 ζ _` for a primitive `n`-th root of
     unity `ζ` (which exists since `K` is separably closed of characteristic `0`) gives
     `ζ^{(n/d) k} = 1`, so `n ∣ (n/d) k`, that is `d ∣ k`.
  3. Hence `ι : ℤ/d → H⁰(Γ, Hom(u_{E/F,n}, Kˣ))`, `1 ↦ y₀`, is injective, and `ψ₀ : ℤ/d → ℚ/ℤ`,
     `1 ↦ q`, is well defined because `d q = 0`. Since `ℚ/ℤ` is divisible, hence injective
     (Baer's criterion, `Module.Baer.of_divisible`), `ψ₀` extends along `ι` to
     `ψ : H⁰(Γ, Hom(u_{E/F,n}, Kˣ)) → ℚ/ℤ` with `ψ y₀ = q`.
  4. By local Tate duality (`tatePairing_bijective`, surjectivity) `ψ` is the pairing with the
     class of a cocycle `z` of `H²(Γ, u_{E/F,n})`; `z` comes from the locally constant
     `2`-cocycle `isTwoCocycle_cochainOf z`, and `tatePairing_cohomologyπ_cocycleOfFun_of_eq`
     turns `ψ y₀ = q` into `HasInvariant (invariant F K) (χ₀ ∘ c) q`.
