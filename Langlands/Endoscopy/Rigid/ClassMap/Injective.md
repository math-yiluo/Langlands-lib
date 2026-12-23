# Injectivity of `ξ* : Hom(u, Z)^Γ → H²(Γ, Z)` for split `Z`

Module `Langlands.Endoscopy.Rigid.ClassMap.Injective`.

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
Proposition 3.2 (printed p. 572): if the finite multiplicative group `Z` is split, then
`ξ* : Hom(u, Z)^Γ → H²(Γ, Z)` is injective. Kaletha deduces this from Poitou–Tate duality. The
Lean proof below argues directly with the invariants of the canonical class, character by
character.

Conventions: `Z` is given by its finite group of `K`-points `A` with a Galois action, and
`Hom(u, Z)^Γ` by the algebraic (`IsAlgebraicHom`) Galois-equivariant homomorphisms
`φ : U F K →* A`. "`Z` split" is the hypothesis `χ(σ a) = σ(χ(a))` for every character
`χ : A →* Kˣ`, that is, `Γ` acts trivially on `X^*(Z) = Hom(A, Kˣ)`.

## Declarations

- `GerbeCocycles` supplies `IsLocalInvariant.charZero_base` for `F` and
  `IsLocalInvariant.charZero_sepClosure` for its separable closure `K`.
- `hasInvariant_eq_zero_of_coboundary`: if `f(σ, τ) = σ(b(τ)) b(στ)⁻¹ b(σ)` for a locally
  constant `b : Γ → Kˣ`, then every invariant of `f` is `0`. The class of `f` in `H²(Γ, Kˣ)` is
  `0` (`cohomologyπ_two_eq_zero_iff`), and a local invariant vanishes at `0`
  (`IsLocalInvariant.eq_zero_iff`).
- `dvd_of_rationalClass_div_eq_zero`: `n ∣ a` when `a/n` is `0` in `ℚ/ℤ`.
- `levelCharacter_eq_one_of_dvd`: the character `a · N_{E/F}` of `u_{E/F,n}` is trivial when
  `n ∣ a`. Its value `∏_τ f(τ)^a` is a product of `n`-th roots of unity raised to a multiple of `n`.
- `classMap_injective`: the theorem. Let `W` be a canonical extension (`W.IsCanonical inv`) with
  a continuous section `s` and its cocycle `ξ`. Let `A` be finite with `Γ` acting trivially on its
  characters. Let `φ : u → A` be algebraic and Galois equivariant with `φ ∘ ξ` a coboundary.
  Then `φ = 1`.

## Proof of `classMap_injective`

1. `W.IsCanonical inv` provides a continuous section `s₀` with cocycle `ξ₀` such that, for every
   level `i` and every character `a · N_{E/F}`, the cocycle `(a · N_{E/F}) ∘ levelProj i ∘ ξ₀`
   has invariant `-a/n`. By `UExtension.isTwoCoboundary_div_comp_iff`
   (`Langlands.Endoscopy.Rigid.ClassMap.Section`), `φ ∘ ξ₀` is a coboundary too, say of the
   locally constant `b`.
2. Write `φ = ψ ∘ levelProj i`. Suppose `ψ(levelProj i x) ≠ 1`. Characters separate the points of
   the finite group `A`, since `K` has enough roots of unity
   (`CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity`). So some `χ : A →* Kˣ` has
   `χ(ψ(levelProj i x)) ≠ 1`.
3. The hypothesis on `A` makes `χ ∘ ψ ∘ levelProj i` Galois equivariant. By
   `exists_eq_levelCharacter_of_comp` (`Langlands.Endoscopy.Rigid.ClassMap.Elements`),
   `χ ∘ ψ = a · N_{E/F}` for some `a`.
4. `χ ∘ φ ∘ ξ₀` is the coboundary of `χ ∘ b`, again by the hypothesis on `A`. So its invariant
   `-a/n` is `0` (`hasInvariant_eq_zero_of_coboundary`). Hence `n ∣ a`, the character
   `a · N_{E/F}` is trivial (`levelCharacter_eq_one_of_dvd`), and `χ(ψ(levelProj i x)) = 1`.
   This contradicts step 2.
