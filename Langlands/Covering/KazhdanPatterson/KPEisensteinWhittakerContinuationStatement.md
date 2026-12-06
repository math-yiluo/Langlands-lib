# Continuation and residue of the Whittaker coefficients of the Eisenstein series

The module `Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerContinuationStatement` states
the first and the third assertions of Theorem II.2.3 of Kazhdan and Patterson (§II.2, p. 121).
They concern the Whittaker coefficient

    Ψ*(ω, f) = ∫_{N(K) \ N(𝔸_K)} E(n, ω, f) ψ̄(n) dn

of the Eisenstein series of the number field cover of `GL_r(𝔸_K)`, and its normalization
`Ψ(ω, f) = ∏_{α > 0} L(‖·‖ ω^n_α) Ψ*(ω, f)` (p. 120):

1. `Ψ` continues to a meromorphic function of `ω`, and its singularities in the closed positive
   chamber `Ω₊` lie on the hyperplanes `T_α = {ω : ω^n_α = ‖·‖}`;
2. (the functional equations `Ψ(ω, f) = Ψ(ʷω, I''_w f_*)`, not stated here);
3. at an exceptional `ω₀` there is a constant `a > 0` with
   `lim_{ω → ω₀} Ψ(ω, f) (∏_{α > 0} L(ω^n_α))⁻¹ = a · (Whittaker coefficient of θ(·, f))`.

The module states the first and the third assertion and does not prove them.

## The statement

`KPEisensteinWhittakerContinuationProperties D c hOpen hπ hA σ hσ ε` takes the data of
`KPEisensteinHolomorphyProperties`:

- a quasicharacter `ω` of `kpPowerCenterPreimage D c` (`H̃_{n,𝔸} Z̃_𝔸`) extending `ε`
  (`IsKPEisensteinCharacter`), with real exponent `l` (`IsKPEisensteinExponent`);
- Hecke characters `χ i j` with `IsKPRootPowerHeckeCharacter D c ω i j (χ i j)` for `i < j` (the
  root characters `ω^n_α`) and their completed L-functions `Λ i j`
  (`HeckeCharacter.IsCompletedLFunction`);
- a function `Eis ν f g` that equals the Eisenstein series `kpEisensteinSeries D σ (F ν)` of the
  flat family `F` through `f` on the dominant cone (`IsKPEisensteinDominant (l + Re ν)`), and that
  is meromorphic on `ℂʳ` and holomorphic on the open dense set `U`
  (`Langlands.Analysis.Meromorphic.IsMeromorphicOn`), for every `f ∈ 𝓕₀(ω)` and every `g`.

Here `𝓕₀(ω) = kpEisensteinSections D c σ hOpen hπ hA hσ ω`. It adds a continuous character `ψ` of
`𝔸_K` that is trivial on `K` and not trivial. For every `f ∈ 𝓕₀(ω)` write
`W(φ) = borelWhittakerCoefficient U_σ ψ φ 1`, with `U_σ = kpNumberFieldUnipotentLiftFamily D hOpen
hπ σ hA hσ`. This is the Whittaker coefficient `∫_{N(K) \ N(𝔸_K)} φ(ñ) ψ̄(∑ᵢ n_{i,i+1}) dn` for the
Haar probability measure, computed in the adelic topology `D.adelicTopology`. The property asserts:

1. **Continuation.** `ν ↦ W(Eis ν f)` is meromorphic on `ℂʳ` and holomorphic on `U`
   (`IsMeromorphicOn … U`).
2. **Singularities.** Let `ν₀` satisfy `l_j + Re ν₀_j ≤ l_i + Re ν₀_i` for `i < j`, and
   `χ i j ‖·‖^{n(ν₀_i - ν₀_j)} ≠ ‖·‖` as functions on the ideles for every `i < j`. Then there are a
   neighbourhood `W` of `ν₀` and a function `h` holomorphic on `W` with
   `∏_{i<j} Λ i j (1 + n(ν_i - ν_j)) · W(Eis ν f) = h(ν)` for every `ν ∈ W ∩ U` at which every
   `Λ i j` is analytic at `1 + n(ν_i - ν_j)`.
3. **The residue.** If `ω` is exceptional (`IsKPAdelicExceptionalCharacter`) and `θ` is a residue
   of `Eis` at `0` on `𝓕₀(ω)` (`IsKPExceptionalResidue`), there is a real number `a > 0` such that,
   as `ν → 0` through the points `ν ∈ U` at which every `Λ i j` is analytic at `n(ν_i - ν_j)` and
   at `1 + n(ν_i - ν_j)`,

       ∏_{i<j} Λ i j (1 + n(ν_i - ν_j))  ⟶  a,
       (∏_{i<j} Λ i j (n(ν_i - ν_j)))⁻¹ · ∏_{i<j} Λ i j (1 + n(ν_i - ν_j)) · W(Eis ν f)  ⟶  a · W(θ f).

`KPEisensteinWhittakerContinuationStatement` asserts `KPEisensteinWhittakerContinuationProperties`
for the cover built from the Hilbert symbol of Kazhdan and Patterson
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c` and its rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`, for every injective character `ε` of `μ_n(K)`.
The hypotheses on the local Steinberg data are those of `KPEisensteinHolomorphyStatement`. The
statement also assumes `CompactSpace (AdeleQuotient K)`, which the Haar probability measures of the
Whittaker averages use.

## Reading of the statement

- **The L-functions.** As in `KPEisensteinHolomorphyStatement`, the quasicharacter `ω|·|^ν` has
  root characters `χ i j ‖·‖^{n(ν_i - ν_j)}`. So Kazhdan and Patterson's `L(‖·‖ (ω|·|^ν)^n_α)` and
  `L((ω|·|^ν)^n_α)` for `α = (i, j)` are `Λ i j (1 + n(ν_i - ν_j))` and `Λ i j (n(ν_i - ν_j))` up
  to the factor `π^{r₂}` (`r₂` the number of complex places of `K`). Their complex local factor
  `(2π)^{1-s} Γ(s)` (§I.6, p. 101) is `π` times Tate's `2(2π)^{-s} Γ(s)`, which
  `HeckeCharacter.IsCompletedLFunction` uses. In particular
  `Ψ(ω|·|^ν, f) = π^{r₂ r(r-1)/2} ∏_{i<j} Λ i j (1 + n(ν_i - ν_j)) W(Eis ν f)`, and the constant does
  not change holomorphy.
- **The quotient in the third assertion.** The factors `π^{r₂}` cancel in
  `Ψ(ω, f) (∏_{α > 0} L(ω^n_α))⁻¹`, so the left side of the third assertion is the quotient of
  Kazhdan and Patterson. Their residue `θ` is formed with their L-functions and is `π^{-r₂ r(r-1)/2}`
  times the residue `θ` of `IsKPExceptionalResidue`. Their constant `a`, the value of their
  `∏_{α > 0} L(‖·‖ ω₀^n_α)`, is `π^{r₂ r(r-1)/2}` times the constant `a` here. The products `a · W(θ f)`
  therefore agree.
- **The constant `a`.** For an exceptional `ω` the root character of `(i, j)` is `‖·‖^{j-i}` (see
  the page of `KPExceptionalResidueStatement`). So, away from a discrete set of `s`, `Λ i j (s)` is
  the completed Dedekind zeta function `ξ_K(s + j - i)` in Tate's normalization. It is holomorphic
  and positive at `s = 1`. There are `r - h` positive roots of height `h = j - i`, so the limit is
  `a = ξ_K(2)^{r-1} ξ_K(3)^{r-2} ⋯ ξ_K(r)`. This is the value `Z_k(2)^{r-1} Z_k(3)^{r-2} ⋯ Z_k(r)`
  of the proof on p. 121, up to the factor `π^{r₂ r(r-1)/2}` of the normalization. The statement
  asserts the existence of `a > 0` and identifies it as the limit of
  `∏_{i<j} Λ i j (1 + n(ν_i - ν_j))`. It does not write `a = ∏_{i<j} Λ i j 1`, because the predicate
  `IsCompletedLFunction` fixes `Λ i j` only away from a discrete set (see the page of
  `HeckeCompletedLFunction`), and so it does not fix the value `Λ i j 1`. The limit fixes `a`,
  because the filter is not trivial (next item).
- **Where the identities are asserted.** `Eis` is fixed only on `U`, and `Λ i j` only away from a
  discrete set. The second assertion is therefore made at the points of `U` where every
  `Λ i j (1 + n(ν_i - ν_j))` is analytic, and the limits of the third are taken through the points
  of `U` where all factors are analytic. These points form an open dense set near `ν₀` and near `0`.
  `U` is open and dense, and the points where some `Λ i j` is not analytic lie on countably many
  affine hyperplanes, locally finitely many. So `h` is unique, the limits are unique, and the second
  assertion says that `Ψ` extends holomorphically across all singular points near `ν₀`.
- **Which `Eis`.** As in `KPEisensteinHolomorphyStatement`, the statement holds for every `Eis`
  and `U` with the two listed properties. Such functions exist by the meromorphic continuation of
  Theorem II.1.3, and any two agree at the points where both are holomorphic.
- **The parameter.** `ν ∈ ℂʳ` includes the determinant direction `(1, …, 1)`. Twisting by
  `‖det‖^s` multiplies the Eisenstein series by `‖det g‖^s` and changes neither `Ω₊` nor the `T_α`.
  The limit over `ℂʳ` asks for continuity in that direction as well. As in
  `KPEisensteinHolomorphyStatement`, `Ω₊` is the closed condition `⟨σ(ω|·|^ν), α⟩ ≥ 0` for the
  positive roots, that is `l_j + Re ν_j ≤ l_i + Re ν_i` for `i < j`.
- **Small rank.** For `r ≤ 1` there is no root, the products are empty, `a = 1`, and the third
  assertion says that `W(Eis ν f) → W(θ f)`.

## Relation to Kazhdan and Patterson

- **The theorem as printed.** On p. 121: "`Ψ(ω, f_*)` can be continued to a meromorphic function
  in `ω` whose singularities in `Ω₊` lie in `⋃_{α > 0} {ω ∈ Ω₊ : ω^n_α = ‖·‖_𝔸}`. It satisfies the
  functional equations `Ψ(ω, f_*) = Ψ(ʷω, I''_w f_*)` (`w ∈ W`). Moreover, there exists a constant
  `a > 0` so that if `f_* = ⊗ f_{*,v}` then one has
  `lim_{ω → ω¹} (Ψ(ω, f_*) (∏_{α > 0} L(ω^n_α)⁻¹)) = a · ∑_{η ∈ H̃_{*,𝔸}\H̃_𝔸} c(η) ∏_v ⟨λ_{η_v}, f_{*,v}⟩`."
  `Ω₊ = {ω : ⟨σ(ω), α⟩ ≥ 0 (α ∈ Φ₊)}` and `T_α` are defined on p. 111.
- **The sections.** Kazhdan and Patterson write `Ψ(ω, f_*)` for `f_* ∈ 𝓕_*(ω_*)`; by p. 120 it is
  the coefficient of the Eisenstein series `E(·, ω, f₀)` of the section `f₀ ∈ 𝓕₀(ω)` attached to
  `f_*` (pp. 108–109). The statement is written directly for `f ∈ 𝓕₀(ω)`.
- **The right side of the third assertion.** The sum on the right is the right side of Theorem
  II.2.2 (p. 120), which equals the Whittaker coefficient `∫ ē(n) θ(n, f₀) dn` of the residue. In
  the Corrections (1985) it is replaced by a limit over finite sets of places `S`, with the factor
  `T(S)`. The statement writes the right side as `a · W(θ f)`, which makes sense for every `f` and
  does not need `f_*` to be a pure tensor. Combined with `KPThetaWhittakerStatement`, the limit
  formula of Theorem II.2.2 in its corrected form, it gives the display of the source for pure
  tensors. Kazhdan and Patterson's proof says that "the description of the singularity follows
  from Theorem II.2.2" and gives the value of `a`.
- **The functional equations.** The second assertion is not stated. Its operators
  `I''_w(⊗ f_{*,v}) = ⊗_v I''_{w,v}(f_{*,v})` (p. 120) are tensor products of the local operators
  `I''_{w,v}` of §II.1, one at every place. The Library does not attach to the adelic cover given by `D`
  the local principal series of the completions, so these operators are not available.
- **The limit `ω → ω¹`.** In the source `ω` runs over the complex manifold of quasicharacters near
  the exceptional point `ω¹`. Its points near `ω¹` are the twists `ω¹|·|^ν` with `ν` near `0`, so the
  limit is taken over `ν → 0` in `ℂʳ`.
- **Generality.** `KPEisensteinWhittakerContinuationProperties` is stated for every restricted
  product cover with finite coefficients killed by `n` and a lift `σ` of `GL_r(K)`, as
  `KPEisensteinHolomorphyProperties` is. `KPEisensteinWhittakerContinuationStatement` specializes it
  to the cover of Kazhdan and Patterson. Number fields only.

## Sources

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
page − 33.

- §I.6, printed p. 101 (PDF p. 68): the complex local factor `(2π)^{1-s} Γ(s)`.
- §II.1, printed pp. 108–109 (PDF pp. 75–76): `𝓕₀(ω)`, `𝓕_*(ω_*)` and the map `f_* ↦ f₀`.
- §II.1, printed p. 110 (PDF p. 77): the root characters `ω^n_α = ω ∘ H_α` and `L(ω^n_α)`.
- §II.1, printed p. 111 (PDF p. 78): `Ω₊`, the hyperplanes `T_α`, Theorem II.1.3.
- §II.1, printed p. 113 (PDF p. 80): exceptional `ω` and the residue `θ`.
- §II.2, printed p. 118 (PDF p. 85): the character `e`.
- §II.2, printed p. 120 (PDF p. 87): Theorem II.2.2, the functions `Ψ*(ω, f_*)` and `Ψ(ω, f_*)`,
  and the operators `I''_w`.
- §II.2, printed p. 121 (PDF p. 88): Theorem II.2.3 and its proof, with the value of `a`.

D. A. Kazhdan and S. J. Patterson, *Corrections to: Metaplectic forms*, Publ. Math. IHÉS 62 (1985),
419, DOI 10.1007/BF02698809. Source `kazhdan-patterson-1985-corrections-metaplectic-forms`. The
corrected form of Theorem II.2.2.
