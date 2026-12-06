# The residues of the Kazhdan–Patterson Eisenstein series at the exceptional points

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement` states the
existence and the first properties of the residues of Kazhdan and Patterson (§II.1, p. 113)

`θ(g, f₀) = lim_{ω' → ω} (∏_{α>0} L((ω')_α^n))^{-1} E(g, ω', f₀)`

at an exceptional quasicharacter `ω`, for the number field cover of `GL_r(𝔸_K)` built from their
Hilbert symbol. A quasicharacter `ω` is exceptional when its root character `ω_α^n` is the idele
norm `‖·‖` for every simple root `α`. The statement asserts three things for every section `f₀` of
the flat family through `𝓕₀(ω)`: the limit exists, it is a smooth metaplectic form, and
`f₀ ↦ θ(·, f₀)` commutes with right translations. These are the properties that Kazhdan and
Patterson use (§II.2, p. 118) to define the automorphic representation `π_θ` of the cover by right
translation on the span `V_θ` of the residues. The statement is the proposition
`Langlands.KazhdanPatterson.KPExceptionalResidueStatement`. It is not proved here.

## Setting

The setting is that of `Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyStatement`, whose
page describes it in detail. `K` is a number field and `n` a positive integer, with a primitive
`n`-th root of unity in `K` (`hζ`), `r` a natural number and `c` an integer. The cover is
`D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, an extension of
`GL_r(𝔸_K)` by `μ_n(K) = rootsOfUnity n K`. Under the premises `hcoeff` and `hTor`,
`σ = WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor` lifts
`GL_r(K)` to the cover over the rational embedding. The local extensions carry topologies making
them topological groups, with the lifted levels open at almost all places (`hOpen`) and the
projections local homeomorphisms (`hπ`). `ε : μ_n(K) →* ℂˣ` is an injective character, the
embedding of the coefficients that Kazhdan and Patterson fix in §II.1 (p. 107).

The proposition `KPExceptionalResidueProperties D c hOpen hπ hA σ hσ ε` formulates the assertions
for any restricted-product cocycle data `D` with coefficients killed by `n` (`hA`), any integer `c`
and any lift `σ` of the rational points over the rational embedding (`hσ`). The statement asserts
it for the cover above, with the same `c`, its rational lift, the proof that `n`-th roots of unity
are killed by `n` as `hA`, and every injective `ε`.

From `Langlands.Covering.KazhdanPatterson.KPEisensteinSeries` the statement uses the subgroup
`kpPowerCenterPreimage D c` (the group `H̃_{n,𝔸} Z̃_𝔸`), the conditions
`IsKPEisensteinCharacter D c σ ε ω` and `IsKPEisensteinExponent D c ω l` (a continuous
quasicharacter extending `ε`, trivial on the lifted rational elements, with real exponent
`l ∈ ℝʳ`), the space `kpEisensteinSections D c σ hOpen hπ hA hσ ω` (the space `𝓕₀(ω)`), the series
`kpEisensteinSeries D σ f` and the convergence condition `IsKPEisensteinDominant`. From
`Langlands.Covering.GenuineEisensteinContinuation` it uses `IsFlatBorelFamily` (the flat family
`F ν = ‖t(·)‖^ν f` through `f`). From `Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyStatement`
it uses the section-free root characters `IsKPRootPowerHeckeCharacter D c ω i j χ`. From
`Langlands.Global.Factors.HeckeCompletedLFunction` it uses `HeckeCharacter.IsCompletedLFunction χ Λ`
(`Λ` is the completed L-function `s ↦ L(χ‖·‖^s)`, archimedean factors included). From
`Langlands.Covering.KazhdanPatterson.KPMetaplecticForms` it uses `IsKPSmoothMetaplecticForm D σ ε`,
and from `Langlands.Analysis.Meromorphic.AnalyticSystems` the predicate `IsMeromorphicOn` on `ℂʳ`.
Right translation `(R(h) φ)(g) = φ(g h)` is `Whittaker.rightTranslation ℂ D.cocycle.Extension h`.

## The definitions

- `IsKPAdelicExceptionalCharacter D c ω`: for every `i` and `j = i + 1`, every idele `x`, every element
  `m` of the cover over `α^∨(x)` (the diagonal matrix with `x` in position `i` and `x⁻¹` in
  position `i + 1`) and every `m'` over `e_i(-1)` (the diagonal matrix with `-1` in position `i`),

  `ω(m^n [m, m']^{n(n-1)/2}) = ‖x‖`.

  The left side is the section-free expression of the root character `ω_α^n(x)` of
  `IsKPRootPowerHeckeCharacter` for `α = (i, i + 1)`. So `ω` is exceptional exactly when the root
  character of every simple root is the idele norm, which is the definition of Kazhdan and
  Patterson (p. 113). The local counterpart for a cover of `GL_r` over a nonarchimedean local
  field is `Langlands.KazhdanPatterson.IsKPExceptionalCharacter` in
  `Langlands.Covering.KazhdanPatterson.KPRootPowerCharacter`, which the local exceptional
  representations use; the two predicates have distinct names so that both can be used together.
- `IsKPExceptionalResidue D S Λ Eis U θ`: for every `f ∈ S` and every `g`,

  `(∏_{i<j} Λ i j (n(ν i - ν j)))⁻¹ · Eis ν f g  →  θ f g`

  as `ν → 0` through the points of `U` at which every `Λ i j` is analytic at `n(ν i - ν j)`.

## The statement

`KPExceptionalResidueProperties` says: let `ω` be a quasicharacter of `kpPowerCenterPreimage D c`
with `IsKPEisensteinCharacter D c σ ε ω`, with a real exponent `l`, and exceptional. Let `χ i j`
(for `i < j`) be Hecke characters with `IsKPRootPowerHeckeCharacter D c ω i j (χ i j)`, and `Λ i j`
functions with `(χ i j).IsCompletedLFunction (Λ i j)`. Let `Eis : ℂʳ → (cover → ℂ) → cover → ℂ`
and `U ⊆ ℂʳ` satisfy

- (*convergent range*) for `ν` with `IsKPEisensteinDominant (l + Re ν)`, `f ∈ 𝓕₀(ω)` and `F` the
  flat family through `f`, `Eis ν f = kpEisensteinSeries D σ (F ν)`;
- (*meromorphy*) for `f ∈ 𝓕₀(ω)` and every `g`, `ν ↦ Eis ν f g` is meromorphic with domain of
  holomorphy `U`.

Then

1. **Existence.** There is a `θ` with `IsKPExceptionalResidue D 𝓕₀(ω) Λ Eis U θ`.
2. **Properties.** For every such `θ` and every `f ∈ 𝓕₀(ω)`, `θ f` is a smooth metaplectic form
   (`IsKPSmoothMetaplecticForm D σ ε`), and `θ (R(h) f) = R(h) (θ f)` for every `h` in the cover.

`IsKPSmoothMetaplecticForm D σ ε φ` is `IsSmoothGenuineAutomorphicForm` of
`Langlands.Covering.GenuineAutomorphicForms` for the projection to `GL_r(𝔸_K)`: `φ` is continuous,
genuine for `ε`, invariant under `σ(GL_r(K))`, of finite level, smooth at the archimedean places,
finite under the centre of the universal enveloping algebra, and of uniform moderate growth.

## Reading of the statement

- **The normalization.** The quasicharacter `ω|·|^ν` has root characters
  `(ω|·|^ν)_α^n(x) = χ_α(x) ‖x‖^{n(ν_i - ν_j)}` for `α = (i, j)`. So Kazhdan and Patterson's
  `L((ω')_α^n)` at `ω' = ω|·|^ν` is the completed L-function of `χ_α ‖·‖^{n(ν_i - ν_j)}`, the
  product of the local factors over all places. `HeckeCharacter.IsCompletedLFunction` uses Tate's
  local factors. At a complex place, with `a` the argument shifted by the half-weight of the local
  character, Kazhdan and Patterson (§I.6, p. 101) take `(2π)^{1-a} Γ(a)`,
  which is `π` times Tate's factor (3.2.1) `2(2π)^{-a} Γ(a)`, and their other local factors are
  Tate's. So their `L((ω')_α^n)` is `π^{r₂} Λ_α(n(ν_i - ν_j))`, where `r₂` is the number of complex
  places of `K`, and their residue `θ` is `π^{-r₂ r(r-1)/2}` times the limit in the statement. The
  constant changes none of the asserted properties: existence, automorphy, smoothness and
  equivariance hold for one limit if and only if they hold for the other.
  The argument differs by the shift `‖·‖` from the one in Theorem II.1.3
  (`KPEisensteinHolomorphyStatement`), as it does in the source.
- **The factors near `0`.** For an exceptional `ω` the root character of `(i, j)` is `‖·‖^{j-i}`.
  Indeed `ω_α^n = ω ∘ H_α`, and on a cocycle with torus values `torusPairing` the section is
  multiplicative on `n`-th powers of diagonal matrices, because the symbols of `n`-th powers are
  trivial. Hence the root character of `(i, j)` is the product of those of the simple roots
  `(k, k + 1)`, `i ≤ k < j`. So, away from a discrete set of `s`, `Λ i j (s)` is the completed
  Dedekind zeta function `ξ_K(s + j - i) = ∏_v L_v(‖·‖_v^{s+j-i})`. Near `ν = 0` the factor of a
  simple root has a simple pole along the hyperplane `ν_i = ν_{i+1}` and no zero. The other factors are holomorphic and nonzero, since
  `ξ_K` has no zero for `Re s > 1`. So `(∏ Λ)⁻¹` vanishes to first order along the `r - 1`
  simple-root hyperplanes through `0`, where the Eisenstein series has its poles.
- **Uniqueness of the limit.** `Λ i j` is fixed by its predicate only off a discrete set, and `Eis`
  only on `U`. The limit is therefore taken through the points of `U` where every `Λ i j` is
  analytic at its argument. These points are dense near `0`: `U` is open and dense, and the
  points where some `Λ i j` is not analytic lie on countably many affine hyperplanes, locally
  finitely many. So `θ f g` is determined for `f ∈ 𝓕₀(ω)`. The values of `θ` on other functions
  are not constrained. The space `𝓕₀(ω)` is invariant under right translations, so both sides of
  the equivariance are determined.
- **Which `Eis`.** As in `KPEisensteinHolomorphyStatement`, the statement holds for every `Eis` and
  `U` with the two listed properties. Such functions exist by the meromorphic continuation of
  Theorem II.1.3, and any two agree at the points where both are holomorphic.
- **The parameter.** `ν ∈ ℂʳ` includes the determinant direction `(1, …, 1)`. Twisting by
  `‖det‖^s` multiplies the series by `‖det g‖^s` and leaves the normalizing factors unchanged. The
  limit over `ℂʳ` therefore asks for continuity in that direction as well, which holds.
- **Small rank.** For `r ≤ 1` there is no root and every `ω` is exceptional. The product is empty,
  and the residue is the limit of the Eisenstein series itself at `ν = 0`.

## Comparison with the sources

- Kazhdan and Patterson (p. 107) fix an injective homomorphism `ε : μ_n(k) → ℂˣ` and consider only
  quasicharacters `ω` with `ω ∘ i = ε`. The statement assumes `ε` injective in the same way.
- They define `θ` as a limit over the characters `ω'` of the component of `ω` and use its
  existence without comment (p. 113). Their component is parametrized by `ω|·|^ν` with `ν` in the
  zero-sum subspace of `ℂʳ` (p. 108). The Lean statement lets `ν` range over all of `ℂʳ`; the extra
  determinant direction is harmless, as explained under **The parameter** above. It asserts the
  existence of the limit for the flat sections through `f ∈ 𝓕₀(ω)`, pointwise in `g`.
- On p. 118 they note that `θ(γ g, f₀) = θ(g, f₀)` for rational `γ`, that `θ` is slowly increasing,
  and they let the cover act by right translation on `V_θ`. This presupposes that right translation
  preserves `V_θ`, which the equivariance clause gives. The Lean statement asserts the smooth form
  of automorphy, `IsSmoothGenuineAutomorphicForm`, with uniform moderate growth and without finiteness
  under the archimedean maximal compact subgroup, because the sections in `𝓕₀(ω)` are smooth and
  need not be finite under it.
- Their root characters are defined with the section of their cocycle. The Lean statement uses the
  section-free expression of `KPEisensteinHolomorphyStatement`, which agrees with theirs on their
  cocycle.
- The span `V_θ` and the representation `π_θ` are not defined in this module.
- Theorem II.1.4 (p. 114), the inner product formula for the residues, is not stated in this module.
  As printed, its right-hand side diverges already for `n = 1` and `r = 2`, for instance for
  spherical `f₁`. There the exceptional `ω` is `δ_B^{1/2}` up to a unitary character of the
  determinant (the theorem assumes `ω` unitary on `Z_𝔸`), and `Ĩ_{w₀} f₂` is a function of
  the determinant alone. So the inner integral is a multiple of `∫_{N_𝔸} f₁(w₀ n) dn`, the
  intertwining integral at `ρ`, whose unramified factors give the pole of `ζ_K` at `1`. Moreover, as
  a function of `η`, the integrand is `δ_B(η)` times a function of `w₀ n`, and `δ_B` is not
  integrable over the non-compact quotient `H_k \ H_𝔸 / Z_𝔸`.

## The expected proof

Kazhdan and Patterson treat the existence and the properties of `θ` as consequences of the
analysis of §II.1. The argument runs as follows.

1. By Proposition II.1.2 the constant term of `E(g, ω', f₀)` along the Borel subgroup is
   `∑_w I_w(f₀, ω')(g)`. For `ω'` near `ω`, `I_w` is the product of
   `∏_{α>0, wα<0} L((ω')_α^n) L(‖·‖(ω')_α^n)^{-1}` and of finitely many local intertwining
   operators, normalized as on p. 110. The local operators are holomorphic near `ω`, which lies in
   the open positive chamber, where the local intertwining integrals converge absolutely.
   At the other places they fix the canonical unramified vectors. Near `ω` the only poles of the
   L-quotients are the simple poles of `L((ω')_α^n)` along the simple-root hyperplanes. So
   `(∏_{α>0} L((ω')_α^n))^{-1} I_w(f₀, ω')` is holomorphic near `ω` for every `w`.
2. By the principle of the constant term, as in the proof of Theorem II.1.3, the normalized
   Eisenstein series `(∏_{α>0} L((ω')_α^n))^{-1} E(g, ω', f_{ω'})` is holomorphic near `ω`. This
   holds for every holomorphic family of sections `f_{ω'}`, not only flat ones. The limit `θ` is its
   value at `ω`.
3. The normalized series are genuine, invariant under the lifted rational points, of the level of
   `f₀`, and eigenfunctions of the centre of the enveloping algebra, with eigenvalues polynomial in
   `ν`. These properties pass to the value at `ω`. Uniform moderate growth near `ω` follows from the
   bounds on a circle around `ω` in each variable and the Cauchy integral formula.
4. On the convergent range, `R(h) E(F_ν) = E(R(h) F_ν)`. The family `R(h) F_ν` is holomorphic but
   not flat. It differs from the flat family through `R(h) f` by a holomorphic family vanishing at
   `ν = 0`. By step 2 the normalized series of this difference vanishes at `0`, which gives
   `θ(R(h) f) = R(h) θ(f)`.

In the Library this needs the constant term of the Eisenstein series, the principle of the constant
term for the cover, the unramified computation of the local intertwining integrals, the poles of the
completed Dedekind zeta function, and the continuation of the Eisenstein series for holomorphic
families of smooth sections.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed page − 33. §II.1, printed
  p. 107 (PDF p. 74): the injective character `ε` of the coefficients. Printed p. 110 (PDF p. 77):
  the homomorphisms `H_α`, the Grössencharacters `ω_α^n = ω ∘ H_α`, `L(ω_α^n) = ∏_v L_v(ω_α^n)`
  and the normalized operators. Printed p. 111 (PDF p. 78): Theorem II.1.3. Printed p. 113 (PDF
  p. 80): the definition of exceptional `ω` and of `θ(g, f₀)`. Printed p. 114 (PDF p. 81): the
  dependence of `θ` on `ω` and Theorem II.1.4. §II.2, printed p. 118 (PDF p. 85): the space `V_θ`,
  the representation `π_θ` by right translation, the automorphy and slow increase of `θ`. §I.6,
  printed p. 101 (PDF p. 68): their archimedean L-factors, `π^{-a/2} Γ(a/2)` at real places and
  `(2π)^{1-a} Γ(a)` at complex places.
- The completed Hecke L-functions follow Tate, *Number theoretic background*, Proc. Sympos. Pure
  Math. 33, Part II (1979), 3–26, DOI 10.1090/pspum/033.2/546607: §3.1, for the local factors: the
  real factor (3.1.1), printed p. 12 (PDF p. 21), the complex factor `2(2π)^{-a} Γ(a)`, displayed
  as (3.2.1) on printed p. 13 (PDF p. 22), and the nonarchimedean factor (3.1.3), printed p. 13; and §3.5, (3.5.1) and (3.5.3), printed p. 16
  (PDF p. 25), for the global product and its convergence. The normalization is that of
  `Langlands.Global.HeckeGlobalFunctionalEquationStatement`. It differs from that of Kazhdan and
  Patterson by the factor `π` at each complex place.
