# Holomorphy of the normalized Kazhdan–Patterson Eisenstein series

The module `Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyStatement` states the last
assertion of Theorem II.1.3 of Kazhdan and Patterson for the number field cover of `GL_r(𝔸_K)`
built from their Hilbert symbol. Let `ω` be a quasicharacter of `H̃_{n,𝔸} Z̃_𝔸`. Multiply the
continued Eisenstein series `E(g, ω|·|^ν, f_ν)` of a flat family of sections by the completed Hecke
L-functions `L(‖·‖ (ω|·|^ν)_α^n)` of the positive roots `α`. The product is holomorphic in `ν` near
every point of the closed positive chamber `Ω₊` that lies off the hyperplanes
`T_α = {(ω|·|^ν)_α^n = ‖·‖}`. The module also states that the root characters `ω_α^n` are Hecke
characters. The statement is the proposition
`Langlands.KazhdanPatterson.KPEisensteinHolomorphyStatement`. It is not proved here.

## Setting

`K` is a number field and `n` a positive integer, with a primitive `n`-th root of unity in `K`
(`hζ`), `r` a natural number and `c` an integer. The cover is
`D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` of
`Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicCover`, an extension of `GL_r(𝔸_K)` by
`μ_n(K) = rootsOfUnity n K`. It is built from the Hilbert symbol of Kazhdan and Patterson,
`WeilHilbertSymbol.kpNumberFieldPlacePairing hζ`, with determinant twist parameter `c`, from
central coefficient maps `ρ v` of the local special-linear Steinberg kernels (`hc`), subgroups
`J v` of `SL_{r+1}(K_v)` equal to the integral ones at the tame places (`hJ`), and homomorphic
lifts `s v` of them (`hs`). Under the premises `hcoeff` (the values of `ρ v` on the torus defects
are the inverse symbol) and `hTor` (injectivity of the rational torus-quotient projection),
`σ = WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor` lifts
`GL_r(K)` to the cover over the rational embedding. The local extensions carry topologies making
them topological groups, with the lifted levels open at almost all places (`hOpen`) and the
projections local homeomorphisms (`hπ`). `ε : μ_n(K) →* ℂˣ` is an injective character
(`Function.Injective ε`), the embedding of the coefficients that Kazhdan and Patterson fix in
§II.1 (p. 107).

The proposition `KPEisensteinHolomorphyProperties D c hOpen hπ hA σ hσ ε` formulates the
assertion for any restricted-product cocycle data `D` with coefficients killed by `n` (`hA`), any
integer `c` and any lift `σ` of the rational points over the rational embedding (`hσ`). The
statement asserts it for the cover above, with the same `c`, its rational lift, the proof that
`n`-th roots of unity are killed by `n` as `hA`, and every injective `ε`. For a non-injective `ε`
the predicate is not asserted.

From `Langlands.Covering.KazhdanPatterson.KPEisensteinSeries` the statement uses the subgroup
`kpPowerCenterPreimage D c` (Kazhdan and Patterson's `H̃_{n,𝔸} Z̃_𝔸` for their cover), the
conditions `IsKPEisensteinCharacter D c σ ε ω` (a continuous quasicharacter extending `ε`, trivial
on the lifted rational elements) and `IsKPEisensteinExponent D c ω l` (real exponent `l ∈ ℝʳ`), the
space `kpEisensteinSections D c σ hOpen hπ hA hσ ω` (the space `𝓕₀(ω)`), the series
`kpEisensteinSeries D σ f` and the convergence condition `IsKPEisensteinDominant` (`l - ρ` in the
open dominant chamber). From `Langlands.Covering.GenuineEisensteinContinuation` it uses
`IsFlatBorelFamily` (the flat family `F ν = ‖t(·)‖^ν f` through `f`), from
`Langlands.Analysis.Meromorphic.AnalyticSystems` the meromorphy predicate `IsMeromorphicOn` on
`ℂʳ`, and from `Langlands.Global.Factors.HeckeCompletedLFunction` the predicate
`HeckeCharacter.IsCompletedLFunction χ Λ`: `Λ` is the completed L-function `s ↦ L(χ‖·‖^s)` of the
Hecke character `χ`, with the archimedean factors, meromorphic on `ℂ`. The idele norm is
`IdeleAbsoluteValue.full K`, written `‖·‖`.

## The root characters

Kazhdan and Patterson (§II.1, p. 110) attach to a quasicharacter `ω` and a root `α = (i, j)` the
homomorphism `H_α(x) = s(diag(1, …, xⁿ, …, x⁻ⁿ, …, 1))` from the ideles to the cover, with `xⁿ` in
position `i` and `x⁻ⁿ` in position `j`, where `s` is the section of their cocycle, and the
Grössencharacter `ω_α^n = ω ∘ H_α`. The cover `D` above is built from a different cocycle
representing the same extension, so its section does not compute `H_α`.
`IsKPRootPowerHeckeCharacter D c ω i j χ` therefore uses an expression that does not depend on a
section:

`χ(x) = ω(m^n [m, m']^{n(n-1)/2})`,   `[m, m'] = m m' m⁻¹ m'⁻¹`,

for every idele `x` and all elements `m`, `m'` of the cover over `α^∨(x)`, the diagonal matrix with
`x` in position `i` and `x⁻¹` in position `j`, and over `e_i(-1)`, the diagonal matrix with `-1` in
position `i`. The element lies over `α^∨(x)^n` and so in `kpPowerCenterPreimage D c`. The
predicate takes this membership as a hypothesis so that `ω` can be applied.

The element does not depend on the lifts. Changing `m` by a coefficient `a` changes `m^n` by
`a^n = 1`, and the commutator of two lifts depends only on their images, because the coefficients
are central. Hence the element is also preserved by isomorphisms of central extensions over the
identity of `GL_r(𝔸_K)`. For a cocycle whose restriction to the diagonal torus is the torus
pairing of Kazhdan and Patterson, `τ(t, u) = ∏_{a<b} (t_a, u_b) · (det t, det u)^c` (the
definition `torusPairing` of `Langlands.Covering.KazhdanPatterson.Torus`), it equals `s(α^∨(x)^n)`.
Write `h = α^∨(x)` and `u = e_i(-1)`. Bimultiplicativity of `τ` gives
`s(h)^n = τ(h, h)^{n(n-1)/2} s(hⁿ)`, with `τ(h, h) = (x, x⁻¹) = (x, -1)^{-1}`, because
`(x, x) = (x, -1)` for a symbol. The commutator is `[s(h), s(u)] = τ(h, u) τ(u, h)^{-1} = (-1, x)`.
These values have order at most two, so `s(hⁿ) = m^n [m, m']^{n(n-1)/2}`. For odd `n` the
commutator factor is trivial. This is the convention of the Library's local root characters
`kpRootPowerCharacter` (`Langlands.Covering.KazhdanPatterson.KPRootPowerCharacter`), which apply
the cocycle section to the `n`-th power of the coroot for a cocycle with torus values
`torusPairing`. The commutator factor matters for even `n`: `m^n` alone differs from `s(hⁿ)` by the
quadratic character `x ↦ (x, -1)^{n/2}`. At a place where this twist is unramified and nontrivial
and the local root character is unramified, the twist changes the finite Euler factor. A ramified
local root character stays ramified under an unramified twist, and both Euler factors are then `1`.

## The statement

For every quasicharacter `ω` of `kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter D c σ ε ω`
and every real exponent `l` of `ω`:

1. **Root characters.** For all `i < j` there is a Hecke character `χ` with
   `IsKPRootPowerHeckeCharacter D c ω i j χ`.
2. **Holomorphy.** Let `χ i j` (for `i < j`) be such Hecke characters and `Λ i j` functions with
   `(χ i j).IsCompletedLFunction (Λ i j)`. Let `Eis : ℂʳ → (cover → ℂ) → cover → ℂ` and
   `U ⊆ ℂʳ` satisfy
   - (*convergent range*) for `ν` with `IsKPEisensteinDominant (l + Re ν)`, `f ∈ 𝓕₀(ω)` and `F`
     the flat family through `f`, `Eis ν f = kpEisensteinSeries D σ (F ν)`;
   - (*meromorphy*) for `f ∈ 𝓕₀(ω)` and every `g`, `ν ↦ Eis ν f g` is meromorphic with domain of
     holomorphy `U`.

   Let `f ∈ 𝓕₀(ω)`, `g` an element of the cover, and `ν₀ ∈ ℂʳ` with
   - `l j + Re ν₀ j ≤ l i + Re ν₀ i` for all `i < j` (`ν₀ ∈ Ω₊`), and
   - for all `i < j`, not `χ i j (x) · ‖x‖^{n(ν₀ i - ν₀ j)} = ‖x‖` for every idele `x`
     (`ν₀ ∉ T_α`).

   Then there are a neighbourhood `W` of `ν₀` and a function `h` holomorphic on `W`
   (`DifferentiableOn ℂ h W`) such that

   `(∏_{i<j} Λ i j (1 + n(ν i - ν j))) · Eis ν f g = h ν`

   for every `ν ∈ W ∩ U` at which each `Λ i j` is analytic at `1 + n(ν i - ν j)`.

## Reading of the statement

- **The L-functions.** The quasicharacter `ω|·|^ν` has root characters
  `(ω|·|^ν)_α^n(x) = χ_α(x) ‖x‖^{n(ν_i - ν_j)}`, because `|·|^ν` is `∏ ‖t_k‖^{ν_k}` on diagonal
  matrices. So Kazhdan and Patterson's `L(‖·‖ (ω|·|^ν)_α^n)` is `L(χ_α ‖·‖^{1 + n(ν_i - ν_j)})`.
  Their `L(ω_α^n) = ∏_v L_v(ω_α^n)` runs over all places. `HeckeCharacter.IsCompletedLFunction`
  uses Tate's local factors, which differ from theirs only at the complex places. Write `a` for
  the argument shifted by the parity or half-weight of the local character. At a complex place
  Kazhdan and Patterson (§I.6, p. 101) take `(2π)^{1-a} Γ(a)`, while Tate's factor (3.2.1) is
  `2(2π)^{-a} Γ(a)`, so the ratio is `π`. Their real factor `π^{-a/2} Γ(a/2)` is Tate's. Hence
  `L(χ_α ‖·‖^{1 + n(ν_i - ν_j)}) = π^{r₂} Λ_α(1 + n(ν_i - ν_j))` in their normalization, where
  `r₂` is the number of complex places of `K`, and their product over the positive roots is
  `π^{r₂ r(r-1)/2}` times the product in the statement. A nonzero constant factor does not change
  holomorphy, so the statement is their assertion in Tate's normalization. Since
  `|χ_α| = ‖·‖^{n(l_i - l_j)}`, the archimedean factors of `Λ_α(1 + n(ν_i - ν_j))` are values of
  `Γ_ℝ` and `Γ_ℂ` at arguments whose real parts are at least `1 + n(λ_i - λ_j)` with
  `λ = l + Re ν`; the parity or half-weight shift of the local character only adds a nonnegative
  amount. This bound is at least `1` on `Ω₊`. They have neither zeros nor poles there, so near `Ω₊` holomorphy is the same for the
  completed and for the finite L-functions.
- **Values at exceptional points.** `Λ i j` is fixed by its predicate only off a discrete set (see
  the page of `HeckeCompletedLFunction`), and `Eis` only on `U`. The identity is therefore asserted
  only at points of `U` where every `Λ i j` is analytic at its argument. These points form an open
  dense subset of `W`: `U` is open and dense, and the points where some `Λ i j` is not analytic lie
  on countably many affine hyperplanes, locally finitely many. So `h` is unique, and the statement
  says that the product extends holomorphically across all singular points near `ν₀`.
- **Which `Eis`.** The statement holds for every `Eis` and `U` with the two listed properties.
  Such functions exist by the meromorphic continuation in the first part of Theorem II.1.3. On
  their domains they agree with each other. Suppose two meromorphic functions on `ℂʳ` agree on a
  nonempty open set. The local quotients of holomorphic functions on connected open sets, and the
  connectedness of `ℂʳ`, make them agree at every point where both are holomorphic. The convergent
  range is open and meets every dense open set. So the statement concerns the continued Eisenstein
  series, for each `f` and `g`.
- **The parameter.** `ν ∈ ℂʳ` includes the determinant direction `(1, …, 1)`. Twisting by
  `‖det‖^s` multiplies the series by `‖det g‖^s` and changes neither `Ω₊` nor the `T_α`, which
  depend only on the differences `ν_i - ν_j`. `Ω₊` is the closed condition
  `⟨σ(ω|·|^ν), α⟩ ≥ 0` for the positive roots `α`. Its points need a neighbourhood `W` that leaves
  `Ω₊`, which is what holomorphy on a closed set means.
- **Root characters.** The first clause is the remark of Kazhdan and Patterson that `ω_α^n` is a
  Grössencharacter: continuous, multiplicative and trivial on `K^×`. In their cocycle,
  multiplicativity follows from `s(α^∨(xⁿ)) s(α^∨(yⁿ)) = s(α^∨((xy)ⁿ))`, because the symbols of
  `n`-th powers are trivial. The section is multiplicative on the rational diagonal torus by the
  product formula, so it differs there from the rational splitting by a homomorphism into `μ_n`.
  This homomorphism is trivial on `n`-th powers, which gives triviality on `K^×`. A Hecke character
  satisfying `IsKPRootPowerHeckeCharacter` is unique, since it is determined on the ideles.

## Comparison with the sources

- Kazhdan and Patterson (p. 107) fix an injective homomorphism `ε : μ_n(k) → ℂˣ` and consider only
  quasicharacters `ω` with `ω ∘ i = ε`. The statement assumes `ε` injective in the same way.
- Kazhdan and Patterson state the assertion for holomorphic sections `f₀ ∈ 𝓕₀(U)` over an open set
  `U ⊇ Ω₊` of the parameter space. The Lean statement uses the flat sections through
  `f ∈ 𝓕₀(ω)`, as in the first part of Theorem II.1.3, and states holomorphy pointwise in `g`.
- Their parameter is the component `Ω_ω` of characters. The Lean statement parametrizes it by
  `ω|·|^ν`, `ν ∈ ℂʳ`, as explained above, with `Ω₊` and `T_α` written in terms of `ν` and the real
  exponent `l` of `ω`.
- Their root characters are defined with the section of their cocycle. The Lean statement uses the
  section-free expression of the previous section, which agrees with theirs on their cocycle.
- Their `L(‖·‖ ω_α^n)` is a meromorphic function of `ω`. The Lean statement takes any meromorphic
  `Λ_α` satisfying `HeckeCharacter.IsCompletedLFunction` and evaluates it only where it is analytic.
  `Λ_α` is in Tate's normalization, and their completed L-function is `π^{r₂}` times it (see
  above).

## The expected proof

Kazhdan and Patterson (pp. 111–113) argue as follows.

1. By the principle of the constant term, the singularities of `∏_α L(‖·‖ω_α^n) E(g, ω, f₀)` are
   those of its constant term along the Borel subgroup. By Proposition II.1.2 the constant term is
   `∑_w I_w f₀`. After normalizing each `I_w` by the product of `L(ω_α^n) L(‖·‖ω_α^n)^{-1}` over
   the roots `α > 0` with `wα < 0`, its local factors are the canonical unramified vectors at almost
   all places. Its singularities in `Ω₊` then lie on the sets `ω_α^n = ‖·‖` and `ω_α^n = 1`, because
   `L(χ)` is holomorphic except where `χ = 1` or `χ = ‖·‖`.
2. It remains to show that there is no singularity along `ω_α^n = 1`. By the functional equations
   and Proposition I.2.3 b), the polar divisor near a singular point `ω₀ ∈ Ω₊ − ⋃_α T_α` is
   invariant under the stabilizer of `ω₀` in the Weyl group, and it is a union of hyperplanes
   `{ω_α^n = 1}` through `ω₀`. Kazhdan and Patterson (p. 112) conclude that it suffices to treat
   points where exactly one positive root has trivial root character, and they say that this root
   is necessarily simple. That last claim does not hold as stated. Take `n = 1`, `GL₃` over `ℚ`,
   the diagonal characters `(1, ‖·‖^{it}, 1)` with `t` real and nonzero, and `ν₀ = 0`. This point
   lies in the closed chamber, all root characters are unitary so it lies on no `T_α`, and only the
   nonsimple root `(1, 3)` has trivial root character. A proof must therefore supply its own
   reduction from arbitrary points of `Ω₊ − ⋃_α T_α` to points where the active root is simple.
3. Kazhdan and Patterson (p. 113) treat a point `ω` at which a simple root `α₀` with reflection `s`
   has `ω_{α₀}^n = 1` and `ω_α^n ≠ 1` for the other positive roots, and pair the terms for `w`
   and `w s`. They say that the sets `N(w s)` and `N(w)` differ exactly by `α₀`, where
   `N(x) = {α > 0 : x α < 0}`. That is not true as printed: in `GL₃` with `s = (12)` and
   `w = (23)`, `N(w) = {(2,3)}` and `N(w s) = {(1,2), (1,3)}`. What holds is
   `N(w s) ∖ {α₀} = s(N(w) ∖ {α₀})`, with `α₀` in exactly one of the two sets. The reflection `s`
   permutes the positive roots other than `α₀`, and on the divisor `ω_{α₀}^n = 1` it fixes the
   character (`^sω = ω`). So there the L-factors of the two terms for the roots other than `α₀`
   agree after relabelling by `s`. The remaining factor is `L(‖·‖ω_{α₀}^n)` in the term whose
   permutation does not invert `α₀`, and `L(ω_{α₀}^n) = ε(ω_{α₀}^n) L(‖·‖(ω_{α₀}^n)^{-1})` in the
   other. In the parameter transverse to the divisor, `L(‖·‖ω_{α₀}^n)` and
   `L(‖·‖(ω_{α₀}^n)^{-1})` have poles on the divisor with opposite residues. Cancellation then
   reduces to an identity for the local operators `I''_{s,v}` of p. 112. These
   are the `I_{s,v}` normalized by the local `ε`-factor and local L-factors of the root character
   `ω_{α₀}^n`. Here `ω_{α₀}^n = 1` means `^sω = ω` on the centre, so the
   extension `^sω_*` is a second extension of the same character as `ω_*`. The local isomorphisms
   between the spaces of the two extensions (constructed before Lemma I.2.5) combine to a global
   isomorphism `α_s`. The identity to prove is `α_s(⊗_v I''_{s,v} f_{*,v}) = ⊗_v f_{*,v}` in the
   space for `ω_*`. By Lemmas I.2.5 and I.6.2 the left side is a positive multiple of the right
   side, and since `I''_{s,v}` squares to the identity the multiple is `1`. The identity does not hold
   for the global normalized operator `I*_s` of p. 110. For the spherical section of `GL₂` over
   `ℚ` with `n = 1` and root character `‖·‖^z`, `I*_s` acts by `Λ_ℚ(z)/Λ_ℚ(1 + z)`. This ratio
   tends to `−1` as `z → 0`, because the completed zeta function `Λ_ℚ` has residues of opposite
   sign at `0` and `1`.

In the Library this needs the constant term of the Eisenstein series, the principle of the constant
term for the cover, the unramified computation of the local intertwining integrals, and the poles
of completed Hecke L-functions.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed page − 33. §II.1, printed
  p. 107 (PDF p. 74): the paragraph after Lemma II.1.1 fixing the injective character `ε` of the
  coefficients. Printed p. 110 (PDF p. 77): the homomorphisms `H_α`, the Grössencharacters `ω_α^n = ω ∘ H_α` and
  `L(ω_α^n) = ∏_v L_v(ω_α^n)`, and the normalized operators `I*_w`. Printed p. 111 (PDF p. 78):
  `Ω₊ = {ω : ⟨σ(ω), α⟩ ≥ 0 (α ∈ Φ⁺)}`, the hyperplanes `T_α = {ω : ω_α^n = ‖·‖_𝔸}`, and
  Theorem II.1.3 with its last assertion, holomorphy of `ω ↦ ∏_{α>0} L(‖·‖_𝔸 ω_α^n) E(g, ω, f₀)` on
  `Ω₊ − ⋃_α T_α`. Printed pp. 111–113 (PDF pp. 78–80): the proof. §I.6, printed p. 101 (PDF
  p. 68): their archimedean L-factors, `π^{-a/2} Γ(a/2)` at real places
  and `(2π)^{1-a} Γ(a)` at complex places.
- The derivation of the section-free form of `ω_α^n` uses only the cocycle identity and the torus
  pairing of Kazhdan and Patterson §0.1, in the form `torusPairing`.
- The completed Hecke L-functions follow Tate, *Number theoretic background*, Proc. Sympos. Pure
  Math. 33, Part II (1979), 3–26, DOI 10.1090/pspum/033.2/546607: §3.1, for the local factors: the
  real factor (3.1.1), printed p. 12 (PDF p. 21), the complex factor `2(2π)^{-a} Γ(a)`, displayed
  as (3.2.1) on printed p. 13 (PDF p. 22), and the nonarchimedean factor (3.1.3), printed p. 13; and §3.5, (3.5.1) and (3.5.3), printed p. 16
  (PDF p. 25), for the global product and its convergence. The normalization is that of
  `Langlands.Global.HeckeGlobalFunctionalEquationStatement`. It differs from that of Kazhdan and
  Patterson by the factor `π` at each complex place.
