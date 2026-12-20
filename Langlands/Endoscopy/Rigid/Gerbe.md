# The profinite multiplicative group `u` and its canonical extension `W`

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016), 559–632 (source id `kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`; PDF page = printed
page − 557), §3.1 (printed pp. 570–572), §3.2 (p. 572) and the proofs of Theorem 3.1 and of
Lemma 4.5 (pp. 571, 584–585). The author's errata (`kaletha-errata-addenda-2024`, §3) do not
concern §3.1–§3.2.

Throughout, `F` is a field, `K` a Galois extension (in the applications a separable closure)
and `Γ = Gal(K/F)` with its Krull topology. The paper takes `F` local of characteristic `0`;
the definitions below need no such hypothesis, and the statements in
`Langlands.Endoscopy.Rigid.GerbeStatement` impose it through `IsLocalInvariant`.

## Finite levels

Kaletha indexes the finite levels by pairs `(E/F, n)` with `E/F` finite Galois inside `K` and
`n ≥ 1`, ordered by `E ⊆ E'` and `n ∣ m` (the category `𝓘₀`). Here `Level F K` records the open
normal subgroup `N = Gal(K/E)` of `Γ` (field `subgroup`) and `n` (field `order`); by the
Galois correspondence `E ↔ N` is a bijection, `Γ_{E/F} = Γ ⧸ N` (`Level.Quot`) and
`[E : F] = [Γ : N]` (`Subgroup.index`). The order `(N, n) ≤ (N', m)` is `N' ≤ N` and
`n ∣ m`.

- `LevelMaps i` is the group of maps `Γ ⧸ N → Kˣ` with Kaletha's action
  `(σ f)(τ) = σ(f(σ⁻¹ τ))` (p. 570). It is a type synonym so that the pointwise action of
  Mathlib's `Pi` instances does not apply.
- `levelR i` is `R_{E/F}[n](K) = Maps(Γ_{E/F}, μ_n(K))`, the `K`-points of
  `Res_{E/F} μ_n`; `levelDiagonal i` is the diagonal copy of `μ_n(K)` (constant maps).
- `LevelU i` is `u_{E/F,n}(K)`, the quotient of `levelR i` by the diagonal, with the induced
  action (`levelUAction`) and the discrete topology. The source defines `u_{E/F,n}` as the
  cokernel of `μ_n → R_{E/F}[n]` (display (3.1)); its `K`-points are this quotient because
  `K` is separably closed and, in characteristic `0`, `μ_n` is étale, so `H¹(K, μ_n) = 0`.
- `transitionMaps h`, for `i ≤ j`, is Kaletha's map (3.2),
  `(p f)(a) = ∏_{b ↦ a} f(b)^{m/n}`, the product over the fibre `fibre h a` of
  `Γ ⧸ N' → Γ ⧸ N`. The file proves that it maps `R_{E'/F}[m]` to `R_{E/F}[n]` and the
  diagonal to the diagonal (the fibres have equal cardinality, `card_fibre`) and that it is
  Galois equivariant (`transitionMaps_smul`); `transitionU h` is the induced map
  `u_{E'/F,m}(K) → u_{E/F,n}(K)`.

The fibres are finite because `Γ` is compact when `K/F` is Galois (Mathlib) and `N` is open.

## The group `u(K)`

`uSubgroup F K` is the subgroup of compatible families in `∏_i u_i(K)`, and `U F K` is
`u(K) = lim u_{E/F,n}(K)` with the subspace topology of the product of discrete groups (the
profinite topology of the source) and the componentwise Galois action. `levelProj i` is the
projection `u → u_{E/F,n}`.

`IsAlgebraicHom φ` says that `φ : u(K) → A` factors through some `levelProj i`. Kaletha
(p. 571) defines `Hom(u, Z)`, for a finite algebraic group `Z`, as the homomorphisms
`u_{E/F,n} → Z` composed with the projection. Over a separably closed field of characteristic
`0` the finite groups `u_{E/F,n}` and `Z` are constant, and their algebraic homomorphisms are
the homomorphisms of `K`-points; this is how the definition is read on points.

## Invariant characters

`levelCharacter i a ha` is the character `a · Σ_{τ ∈ Γ_{E/F}} [τ]` of `u_{E/F,n}`, namely
`f ↦ ∏_τ f(τ)^a`, defined when `n ∣ a [E : F]` (hypothesis `ha`). Here
`X^*(R_{E/F}[n]) = ℤ/nℤ[Γ_{E/F}]` with `[τ](f) = f(τ)`, the diagonal corresponds to the
augmentation, and `X^*(u_{E/F,n})` is the augmentation kernel (p. 570); its Galois invariants
are the elements `a N_{E/F}` with `n ∣ a [E : F]`, which is the identification
`H⁰(Γ, X^*(u_k)) ≅ (n/d) ℤ/nℤ`, `d = gcd(n, [E:F])`, of the proof of Theorem 3.1.

## The extension and its canonical class

`UExtension F K` is an extension `1 → u → W → Γ → 1` of profinite groups: `W` (field
`carrier`) is a compact Hausdorff totally disconnected topological group, `incl` is a
continuous injective homomorphism from `u(K)` whose image is the kernel of the continuous
surjection `proj` onto `Γ`, and conjugation by `w` acts on `u` through `proj w`.

Kaletha (after Theorem 3.1) lets `ξ ∈ H²(Γ, u)` be the class corresponding to `-1` under
`H²(Γ, u) = lim H²(Γ, u_k) ≅ lim ℤ/(n_k, [E_k : F])`, where
`H²(Γ, u_k) ≅ H⁰(Γ, X^*(u_k))^*` is Poitou–Tate duality, given by
`(z, χ) ↦ inv_F(χ_*(z))`, and the last identification sends a character `ψ` of the cyclic group
`(n/d)ℤ/nℤ` to `d ψ(n/d)`. The proof of Lemma 4.5(2) spells this out: the class `-1` is the one
whose pairing with `n/d · N_{E/F}` is `-1/d`. By additivity its pairing with `a N_{E/F}` is
`-a/n`. `UExtension.IsCanonical inv W` states exactly this for the class of `W`: there are a
continuous section `s` of `proj` and `ξ : Γ × Γ → u(K)` with
`incl(ξ(σ, τ)) = s(σ) s(τ) s(στ)⁻¹` (the cocycle `ξ̇` of the proof of Lemma 3.3) such that for
every level and every admissible `a` the `Kˣ`-valued `2`-cocycle
`(σ, τ) ↦ (a N_{E/F})(ξ(σ, τ))` has invariant `-a/n`. The class of an extension does not depend
on the section; the existential form is therefore equivalent to the universal one.

`HasInvariant inv f q` says that the function `f : Γ × Γ → Kˣ`, read as the inhomogeneous
`2`-cochain `v ↦ f(v 0, v 1)` of the locally constant cochain model
`Langlands.ProfiniteCohomology.cochains` of the units module, is the cochain of a cocycle
`c` with `inv [c] = q`. `cocycleFunction` reads off the cochain of a cocycle.

## The local invariant

`IsLocalInvariant F K inv` says that `F` is a local field of characteristic `0`, `K` a
separable closure, and `inv : H²(Γ, Kˣ) → ℚ/ℤ` its invariant:

- `nonarchimedean`: for some valuation and topology making `F` a nonarchimedean local field of
  characteristic `0`, `inv` is the Library's `GaloisCohomology.Local.invariant F K`
  (normalized by the arithmetic Frobenius);
- `archimedean`: `F` is isomorphic to `ℝ` or `ℂ`, and `inv` sends a nonzero class to `1/2`
  and `0` to `0`, the convention of `GaloisCohomology.realInvariant`. The group
  `H²(Γ, Kˣ)` has two elements for `ℝ` and one for `ℂ`.

Kaletha uses one canonical extension class for real and `p`-adic fields alike; this predicate
lets the statements quantify over both cases at once.
