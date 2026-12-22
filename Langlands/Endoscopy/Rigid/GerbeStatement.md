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
- injectivity when `Z` is split: if every character `χ : A →* Kˣ` satisfies
  `χ(σ • a) = σ(χ(a))` (written `Units.map (σ : K →* K) (χ a)`), then an algebraic equivariant
  `φ` with `φ ∘ ξ_s` a coboundary is trivial.

The class `φ(ξ)` does not depend on `s`, since another section changes `ξ_s` by a coboundary
in `u(K)`; the statement quantifies over all continuous sections.

### The splitness hypothesis

A finite multiplicative group `Z` over `F` is split when `Γ` acts trivially on its character
group `X^*(Z) = Hom(Z_K, 𝔾_m) = Hom(A, Kˣ)`, where `Γ` acts by `(σχ)(a) = σ(χ(σ⁻¹ a))`;
equivalently `Z ≅ ∏ μ_{n_j}` over `F`. Trivial action on `X^*(Z)` says exactly that every
`χ : A →* Kˣ` is Galois equivariant, `χ(σ a) = σ(χ(a))`, which is the hypothesis of the
injectivity clause. This is the hypothesis of the source: the proof of Proposition 3.2 ends
with "when `X^*(Z)` carries a trivial `Γ`-action, this map is an isomorphism".

Trivial Galois action on `A` itself is a different condition (it makes `Z` a constant group),
and it does not suffice. Take `F = ℝ`, `K = ℂ`, `Γ = {1, σ}` and `A = ℤ/3` with trivial
action; complex conjugation inverts `X^*(Z) = μ_3`, so `Z` is not split. Write `(N, n)` for the
level with `subgroup = N` and `order = n`.

- At the level `(⊥, 3)` (so `E = ℂ`), `u_{ℂ/ℝ,3}(ℂ) = Maps(Γ, μ_3)/μ_3 ≅ μ_3` by
  `[f] ↦ f(1)/f(σ)`, and `Γ` acts trivially on it, since `(σf)(1) = f(σ)⁻¹` and
  `(σf)(σ) = f(1)⁻¹`. So `φ = ψ ∘ levelProj (⊥, 3)` with `ψ : μ_3 ≅ ℤ/3` is algebraic and
  Galois equivariant. It is nontrivial: the family with components `[(ζ_n, 1)]` at the levels
  `(⊥, n)` (`ζ_n = e^{2πi/n}`) and `1` at the levels `(⊤, n)` lies in `u(ℂ)`, and `φ` sends it
  to `ψ(ζ_3) ≠ 0`.
- Every locally constant `2`-cocycle `c` of the group `Γ` of order `2` with values in the
  trivial module `ℤ/3` is a coboundary: summing the cocycle identity over the last variable
  gives `2c = δC` with `C(x) = Σ_ρ c(x, ρ)`, so `c = δ(2C)` because `4 ≡ 1 (mod 3)`. In
  particular `φ ∘ ξ_s` is a coboundary.
- A canonical extension for `ℝ` is explicit. The levels `(⊥, n)` are cofinal, so
  `u(ℂ) ≅ lim_n μ_n` with trivial action; let `ε = (ζ_n)_n`,
  `W = (u(ℂ) × ℤ)/⟨(ε⁻¹, 2)⟩`, `s(1) = 1` and `s(σ)` the image of `(1, 1)`. Then
  `ξ_s(σ, σ) = ε` and `ξ_s = 1` elsewhere. At a level `(⊥, n)` with `n ∣ 2a` the character
  `a N_{ℂ/ℝ}` of `u_{ℂ/ℝ,n}(ℂ) ≅ μ_n` is `z ↦ z^a`, so the cocycle `(a N_{ℂ/ℝ})(ξ_s)` takes the
  value `ζ_n^a = ±1` at `(σ, σ)` and `1` elsewhere; it is a coboundary exactly when `ζ_n^a`
  lies in `N(ℂˣ) = ℝ_{>0}`, that is, when `n ∣ a`, so its invariant is `-a/n` (`0` or `1/2`).
  At the levels `(⊤, n)` everything is trivial. Hence `W.IsCanonical inv` for the archimedean
  invariant `inv`.

So `ξ^*(φ)` is trivial while `φ ≠ 1`: with the hypothesis "`σ • a = a` for all `σ` and `a`"
in place of splitness, the injectivity clause would be false. The same failure occurs for
`F = ℚ_5` and `A = ℤ/3` with trivial action: there `H²(Γ, ℤ/3) ≅ H⁰(Γ, μ_3)^* = 0` by local
duality (`ℚ_5` contains no primitive cube root of unity), while for `E` the unramified
quadratic extension of `ℚ_5` (which contains `μ_3`, inverted by the Frobenius) `Γ` acts
trivially on `u_{E/F,3}(K) ≅ μ_3`, which gives a nontrivial algebraic equivariant
`φ : u → ℤ/3` as above.
