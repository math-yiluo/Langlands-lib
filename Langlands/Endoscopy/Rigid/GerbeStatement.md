# Statements on `u` and its canonical extension

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016) (source id `kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), Theorem 3.1 and its proof
(printed pp. 571–572), §3.2 (p. 572) and Proposition 3.2 (p. 572). Definitions are in
`Langlands.Endoscopy.Rigid.Gerbe`. Every statement assumes `IsLocalInvariant F K inv`, that
is, `F` is a local field of characteristic `0` with separable closure `K` and local invariant
`inv`. This file states the results and does not prove them.

## Cocycle conventions

`IsTwoCocycle c` is a locally constant inhomogeneous `2`-cocycle with values in a commutative
`Γ`-group, written multiplicatively: `σ c(τ, ρ) · c(σ, τρ) = c(σ, τ) · c(στ, ρ)`.
`IsTwoCoboundary c` says `c(σ, τ) = σ b(τ) · b(στ)⁻¹ · b(σ)` for a locally constant `b`. These
are the standard inhomogeneous conventions (Neukirch–Schmidt–Wingberg I §2), also those of
the cochain model `Langlands.ProfiniteCohomology.cochains`.

## Theorem 3.1

- `UFirstCohomologyVanishingStatement`: `H¹(Γ, u) = 0`. Every continuous crossed
  homomorphism `c : Γ → u(K)` (`c(στ) = c(σ) · σ c(τ)`, profinite topology on `u(K)`) has the
  form `c(σ) = x⁻¹ · σ x`.
- `LevelSecondCohomologyStatement`: the computation of `H²(Γ, u_k)` in the proof. For each
  level `i = (E/F, n)` with `d = gcd(n, [E:F])`:
  a `2`-cocycle with values in `u_{E/F,n}(K)` is a coboundary exactly when its pairings
  `inv_F((a N_{E/F})_*(c))` with all invariant characters vanish, and every `q ∈ ℚ/ℤ` with
  `d q = 0` is the pairing of some `2`-cocycle with the generator `(n/d) N_{E/F}`. This is the
  isomorphism `H²(Γ, u_k) ≅ H⁰(Γ, X^*(u_k))^* ≅ ℤ/dℤ` of the source. The source then passes to
  the limit (`H²(Γ, u) = lim H²(Γ, u_k)`, Neukirch–Schmidt–Wingberg Corollary 2.7.6) to obtain
  `H²(Γ, u) ≅ ℤ̂` for `F` nonarchimedean and `ℤ/2ℤ` for `F = ℝ`; the statement records the
  levelwise computation, which together with the definition of `IsCanonical` pins down `ξ`.

## The canonical extension (§3.2)

- `CanonicalExtensionExistenceStatement`: some extension of `Γ` by `u` has the canonical class
  (Neukirch–Schmidt–Wingberg Theorem 2.7.7 applied to `ξ`).
- `CanonicalExtensionUniquenessStatement`: two such extensions are isomorphic by a
  homeomorphic group isomorphism compatible with the inclusions of `u` and the projections to
  `Γ`.
- `ExtensionAutomorphismStatement`: the automorphisms of an extension that induce the identity
  on `u` and on `Γ` are the inner automorphisms by elements of `u`; the source derives this from
  `H¹(Γ, u) = 0`. The statement is made for every extension of `Γ` by `u`, as in the source.

## Proposition 3.2

`ClassMapStatement`: for a canonical extension, a continuous section `s` and its cocycle
`ξ_s(σ, τ) = s(σ) s(τ) s(στ)⁻¹`, and a finite commutative group `A` with a smooth Galois action
(the `K`-points of a finite algebraic group `Z` over `F`; in characteristic `0` finite
algebraic groups correspond to such modules):

- surjectivity of `ξ* : Hom(u, Z)^Γ → H²(Γ, Z)`, `φ ↦ φ(ξ)`: every locally constant
  `2`-cocycle `c` differs by a coboundary from `φ ∘ ξ_s` for some algebraic Galois-equivariant
  `φ`;
- injectivity when `Z` is split (trivial action on `A`): an algebraic equivariant `φ` with
  `φ ∘ ξ_s` a coboundary is trivial.

The class `φ(ξ)` does not depend on `s`, since another section changes `ξ_s` by a coboundary
in `u(K)`; the statement quantifies over all continuous sections.
