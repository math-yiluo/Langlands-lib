# Kaletha's Proposition 3.5: `H¹(u → W, Z → S)` is trivial for split tori

Module: `Langlands.Endoscopy.Rigid.SplitTorusVanishingProof`.

The theorem `Langlands.Endoscopy.Rigid.splitTorusVanishing` proves
`Langlands.Endoscopy.Rigid.SplitTorusVanishingStatement` of
`Langlands/Endoscopy/Rigid/CohomologyStatement.lean`: for a field `F` with separable closure `K`,
a local invariant `inv : H²(Γ, Kˣ) → ℚ/ℤ` (`IsLocalInvariant`), an extension `W` of
`Γ = Gal(K/F)` by `u` carrying the canonical class (`UExtension.IsCanonical`), a split torus `S`
over `F` and a finite monomorphism `z : Z → S`, the set `SchemeRigidH1 W z` has at most one
element. This is Proposition 3.5 of T. Kaletha, *Rigid inner forms of real and p-adic groups*,
Ann. of Math. 184 (2016), §3.3.

The source deduces the proposition from the exact sequence (3.5), Hilbert's Theorem 90 for `S`
and the injectivity of `ξ* : Hom(u, Z)^Γ → H²(Γ, Z)` for split `Z` (Proposition 3.2). The Lean
proof takes a more direct route: it shows that every rigid cocycle `W → S(K)` is a coboundary.
It never uses `Z`, the finiteness of `Z` or that `z` is a monomorphism, nor that the level
projections `u → u_{E/F,n}` are surjective.

## Proof

All lemmas are in the namespace `Langlands.Endoscopy.Rigid.SplitTorusVanishing`.

### Compatible roots of unity

Here `K` is separably closed of characteristic `0`.

- `exists_pow_eq`: every unit of `K` has an `m`-th root for every `m > 0` (the polynomial
  `X^m - x` is separable).
- `rootChain ζ`: a chosen sequence with `t₀ = ζ` and `t_{k+1}^{k+1} = t_k`;
  `rootChain_pow_of_le` gives `t_k^{k!/j!} = t_j` for `j ≤ k`.
- `exists_compatible_roots`: for `ζ ∈ μ_n(K)` the family `r(m) = t_m^{n·m!/m}` satisfies
  `r(n) = ζ`, `r(m) ∈ μ_m(K)` and `r(m)^{m/m'} = r(m')` whenever `m' ∣ m`.

### The finite levels `u_{E/F,n}`

For a level `i` (a finite Galois extension `E/F` inside `K` and an order `n`), `levelR i` is
`R_{E/F}[n](K)`, the maps `Γ_{E/F} → μ_n(K)`, and `LevelU i` is its quotient `u_{E/F,n}(K)` by
the constant maps; `levelProj i : u(K) → u_{E/F,n}(K)` is the projection from the inverse limit.

- `singleR i τ ζ`: the element of `R_{E/F}[n](K)` supported at the coset `τ` with value
  `ζ ∈ μ_n(K)`.
- `transitionMaps_mulSingle`: the transition map (3.2) from level `j` to level `i ≤ j` sends the
  map supported at the coset of `κ ∈ Γ` with value `x` to the map supported at the coset of `κ`
  with value `x^{m/n}`, where `m` and `n` are the orders of `j` and `i`.
- `exists_levelProj_eq_single`: the class of `singleR i (κ Γ_E) ζ` is `levelProj i` of an
  element of `u(K)`, namely the family whose level-`j` component is the class of the map
  supported at the coset of `κ` with value `r(m_j)`, for the compatible roots `r` through `ζ`;
  `transitionMaps_mulSingle` shows that this family is compatible.
- `smul_mk_singleR`, `mk_singleR_pow`, `mk_eq_prod_single`, `levelU_pow_order`: `σ` sends the
  class of `singleR i τ ζ` to that of `singleR i (στ) (σζ)`; the class of `singleR i τ (ζ^k)` is
  the `k`-th power of that of `singleR i τ ζ`; every class is the product over `τ` of the classes
  of `singleR i τ (f τ)`; and every element of `u_{E/F,n}(K)` has order dividing `n`.
- `eq_levelCharacter`: a homomorphism `ψ : u_{E/F,n}(K) → Kˣ` with
  `ψ(σ · levelProj x) = σ(ψ(levelProj x))` for all `σ ∈ Γ` and `x ∈ u(K)` equals
  `levelCharacter i a` (the character `f ↦ ∏_τ f(τ)^a`, that is `a · N_{E/F}`) for some `a` with
  `n ∣ a [E : F]`. With a primitive `n`-th root of unity `z₀`, write `ψ(singleR 1 z₀) = z₀^a`;
  then `ψ(singleR 1 ζ) = ζ^a` for all `ζ ∈ μ_n`. The equivariance hypothesis applies to the
  classes of `singleR` because they lie in the image of `u(K)` (`exists_levelProj_eq_single`),
  so `ψ(singleR τ ζ) = ζ^a` for every coset `τ`, and `mk_eq_prod_single` gives `ψ = a · N`.
  Applying this to the constant map `z₀`, whose class is trivial, gives `z₀^{a [E:F]} = 1`, so
  `n ∣ a [E : F]`. This is the classification of invariant characters used in the proof of
  Kaletha's Theorem 3.1, restricted to those characters that the argument below needs.

### The case `S = 𝔾_m`

Here `inv` is a local invariant and `K` a separable closure of `F`.

- `invariant_zero`, `charZero_of_isLocalInvariant`: `inv 0 = 0`, and `K` has characteristic
  `0` (in the nonarchimedean case `F` has characteristic `0` by hypothesis; in the archimedean
  case `F` is isomorphic to `ℝ` or `ℂ`).
- `hasInvariant_coboundary`: if `f(σ, τ) = b(σ) · σ(b(τ)) · b(στ)⁻¹` for a locally constant
  `b : Γ → Kˣ`, then every invariant `q` of `f` (`HasInvariant inv f q`) is `0`: the class of a
  cocycle with cochain `f` is zero by `cohomologyπ_two_eq_zero_iff`, and `inv 0 = 0`.
- `gm_coboundary`: let `c : W → Kˣ` be a locally constant cocycle whose restriction to `u` is
  `ψ ∘ levelProj i` for a homomorphism `ψ : u_{E/F,n}(K) → Kˣ`. Then `c(w) = t⁻¹ · w(t)` for
  some `t ∈ Kˣ`. The proof:
  1. The cocycle identity gives `c(incl x · w) = c(incl x) · c(w)` and
     `c(incl(σx)) = σ(c(incl x))`, so `ψ` satisfies the hypothesis of `eq_levelCharacter` and
     `ψ = levelCharacter i a` with `n ∣ a [E : F]`.
  2. Take the continuous section `s` and the `2`-cocycle `ξ` of `UExtension.IsCanonical`, and
     put `b(σ) = c(s σ)`, which is locally constant. Since `s(σ) s(τ) = incl(ξ(σ,τ)) s(στ)`, the
     cocycle identity gives `c(incl ξ(σ,τ)) = b(σ) · σ(b(τ)) · b(στ)⁻¹`. So
     `(a · N_{E/F})(ξ)` is a coboundary, and its invariant `-[a/n]`, given by the canonical
     class, is `0` (`hasInvariant_coboundary`); by
     `Langlands.ClassFieldTheory.Global.FundamentalClass.rationalClass_eq_zero_iff`, `n ∣ a`.
  3. Then `a · N_{E/F}` is trivial on `R_{E/F}[n](K)`, so `c` is trivial on `u`. Hence `b` is a
     Galois `1`-cocycle (`b(στ) = b(σ) · σ(b(τ))`) and `c(w) = b(proj w)`, because
     `w · s(proj w)⁻¹` lies in the image of `u` (`UExtension.range_incl`).
  4. Hilbert's Theorem 90 (`subsingleton_cohomology_one_unitsModule`, applied through
     `exists_eq_sub_of_crossedHom`) gives `b(σ) = σ(t) / t`, so `c(w) = t⁻¹ · w(t)`.

### The theorem

`splitTorusVanishing`: `GroupScheme.TorusH1.split_coordinates` gives a Galois-equivariant group
isomorphism `e : S(K) ≅ (Kˣ)^I` for the split torus `S`. For a rigid cocycle `z` with restriction
`φ = ψ ∘ levelProj i` to `u` (`IsAlgebraicHom`), each coordinate `w ↦ e(z(w))_j` is a locally
constant cocycle `W → Kˣ` whose restriction to `u` is `(e ∘ ψ)_j ∘ levelProj i`, so
`gm_coboundary` gives `t_j` with `e(z(w))_j = t_j⁻¹ · w(t_j)`. With `t = e⁻¹(t_j)_j` this reads
`z(w) = t⁻¹ · w(t)`. Two rigid cocycles `z₁, z₂` with `zₖ(w) = tₖ⁻¹ · w(tₖ)` satisfy
`z₂(w) = g⁻¹ · z₁(w) · w(g)` with `g = t₁⁻¹ t₂`, since `S(K)` is commutative; so any two classes
of `SchemeRigidH1 W z` are equal.
