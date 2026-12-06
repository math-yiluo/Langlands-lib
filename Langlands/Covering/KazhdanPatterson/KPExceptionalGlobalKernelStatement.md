# The kernel of the residue map at an exceptional point

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelStatement` states the
global step of Theorem II.2.1 of Kazhdan and Patterson for the number field cover of `GL_r(𝔸_K)`
built from their Hilbert symbol. Let `ω` be exceptional, let `𝓕₀(ω)` be the space of sections and
let `θ(·, f₀)` be the residue of the Eisenstein series at `ω`, as in
`Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement`. Kazhdan and Patterson
(§II.1, p. 114) define the normalized long intertwining operator

`Ĩ_{w₀}(f₀, ω) = lim_{ω' → ω} (∏_{α>0} L((ω')_α^n))^{-1} I_{w₀}(f₀, ω')`

and note, by Proposition II.1.2, that it is the constant term of `θ(·, f₀)` along the Borel
subgroup. The statement asserts four things for every `f₀ ∈ 𝓕₀(ω)`:

- the limit `Ĩ_{w₀}(f₀, ω)` exists;
- it is the constant term of `θ(·, f₀)`;
- `f₀ ↦ Ĩ_{w₀}(f₀, ω)` commutes with right translations;
- `θ(·, f₀) = 0` if and only if `Ĩ_{w₀}(f₀, ω) = 0`.

With the equivariance of `f₀ ↦ θ(·, f₀)` from the residue statement, this gives an isomorphism of
representations of the cover from the space `V_θ` of the residues onto the image of `Ĩ_{w₀}`. The
statement is the proposition `Langlands.KazhdanPatterson.KPExceptionalGlobalKernelStatement`. It
is not proved here.

## Setting

The setting is that of `Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement` and
`Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyStatement`, whose pages describe it in
detail. `K` is a number field and `n` a positive integer, with a primitive `n`-th root of unity in
`K` (`hζ`), `r` a natural number and `c` an integer. The cover is
`D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, an extension of
`GL_r(𝔸_K)` by `μ_n(K) = rootsOfUnity n K`. Under the premises `hcoeff` and `hTor`,
`σ = WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor` lifts
`GL_r(K)` to the cover over the rational embedding. The local extensions carry topologies making
them topological groups, with the lifted levels open at almost all places (`hOpen`) and the
projections local homeomorphisms (`hπ`). `ε : μ_n(K) →* ℂˣ` is an injective character, the
embedding of the coefficients that Kazhdan and Patterson fix in §II.1 (p. 107). `μ` is an additive
Haar measure on `𝔸_K` with `IsCovolumeOneAdeleHaar μ` (`meas(𝔸_K / K) = 1`, the measure of
p. 109), which normalizes the intertwining integrals. The instance
`CompactSpace (AdeleQuotient K)` (compactness of `𝔸_K / K`) is a premise, as in
`KPEisensteinConstantTermStatement`; it is used by the constant term.

The proposition `KPExceptionalGlobalKernelProperties D c hOpen hπ hA σ hσ ε μ` formulates the
assertions for any restricted-product cocycle data `D` with coefficients killed by `n` (`hA`), any
integer `c`, any lift `σ` of the rational points over the rational embedding (`hσ`) and any
measure `μ`. The statement asserts it for the cover above, with the same `c`, its rational lift,
the proof that `n`-th roots of unity are killed by `n` as `hA`, every injective `ε` and every `μ`
with `IsCovolumeOneAdeleHaar μ`.

Besides the declarations listed on the page of `KPExceptionalResidueStatement`
(`kpPowerCenterPreimage`, `IsKPEisensteinCharacter`, `IsKPEisensteinExponent`,
`kpEisensteinSections`, `kpEisensteinSeries`, `IsKPEisensteinDominant`, `IsFlatBorelFamily`,
`IsKPRootPowerHeckeCharacter`, `HeckeCharacter.IsCompletedLFunction`, `IsMeromorphicOn`,
`IsKPAdelicExceptionalCharacter` and `IsKPExceptionalResidue`), the statement uses the following,
as `KPEisensteinContinuationStatement` and `KPEisensteinConstantTermStatement` do:

- from `Langlands.Covering.GenuineBorelConstantTerm`: `borelIntertwiningIntegral U μ w φ g`, the
  integral over the coordinates of `N_w(𝔸_K)` along the column section of the lifts `U`, which is
  the operator `I_w φ (g) = ∫_{N_w(𝔸_K)} φ(w⁻¹ ñ g) dn` of Proposition II.1.2 for the lifts of
  Kazhdan and Patterson and `μ` with `IsCovolumeOneAdeleHaar μ`; and `borelConstantTerm U φ`, the
  iterated averages of `φ` over the lifted block radicals, which for continuous functions left
  invariant under the lifted `N(K)`, such as automorphic forms, is the constant term
  `g ↦ ∫_{N(K) \ N(𝔸_K)} φ(ñ g) dn` for the Haar probability measure (see the page of that
  module);
- from `Langlands.Covering.KazhdanPatterson.KPEisensteinSeries`: the lifts
  `kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ` of the unipotent radicals;
- from `Langlands.Covering.GenuineEisensteinContinuation`: `IsBorelIwasawaDiagonal x t`, the diagonal
  ideles `t` of an Iwasawa factorization of `x ∈ GL_r(𝔸_K)`, and
  `borelHeightCharacter ν t = ∏_i ‖t_i‖^{ν_i}`.

`Fin.revPerm` is the longest permutation `w₀ : i ↦ r - 1 - i`. It is its own inverse, so
`(w₀ν)_i = ν(w₀⁻¹ i) = ν (Fin.rev i)`. Right translation `(R(h) φ)(g) = φ(g h)` is
`Whittaker.rightTranslation ℂ D.cocycle.Extension h`.

## The statement

`KPExceptionalGlobalKernelProperties` says: let `ω` be a quasicharacter of
`kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter D c σ ε ω`, with a real exponent `l`, and
exceptional (`IsKPAdelicExceptionalCharacter D c ω`). Let `χ i j` (for `i < j`) be Hecke characters
with `IsKPRootPowerHeckeCharacter D c ω i j (χ i j)`, and `Λ i j` functions with
`(χ i j).IsCompletedLFunction (Λ i j)`. Let `Eis, Iw : ℂʳ → (cover → ℂ) → cover → ℂ` and
`U ⊆ ℂʳ` satisfy

- (*convergent range*) for `ν` with `IsKPEisensteinDominant (l + Re ν)`, `f ∈ 𝓕₀(ω)` and `F` the
  flat family through `f`: `Eis ν f = kpEisensteinSeries D σ (F ν)`, and for every `g` and every
  `t` with `IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t`,

  `borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w₀ (F ν) g = borelHeightCharacter (w₀ν) t · Iw ν f g`;
- (*meromorphy*) for `f ∈ 𝓕₀(ω)` and every `g`, `ν ↦ Eis ν f g` and `ν ↦ Iw ν f g` are meromorphic
  with domain of holomorphy `U`.

Then

1. **Existence.** There is an `Ĩ` with `IsKPExceptionalResidue D 𝓕₀(ω) Λ Iw U Ĩ`: for every
   `f ∈ 𝓕₀(ω)` and `g`, `(∏_{i<j} Λ i j (n(ν i - ν j)))⁻¹ · Iw ν f g → Ĩ f g` as `ν → 0` through
   the points of `U` at which every `Λ i j` is analytic at `n(ν i - ν j)`.
2. **Properties.** For every `θ` with `IsKPExceptionalResidue D 𝓕₀(ω) Λ Eis U θ`, every such `Ĩ`
   and every `f ∈ 𝓕₀(ω)`:
   - (*constant term*) `borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (θ f) = Ĩ f`;
   - (*equivariance*) `Ĩ (R(h) f) = R(h) (Ĩ f)` for every `h` in the cover;
   - (*kernel*) `θ f = 0` if and only if `Ĩ f = 0`.

## Reading of the statement

- **The operator `Ĩ_{w₀}`.** `Iw ν f` is the continued intertwining integral `I_{w₀} f_ν` of the
  flat family, divided by the height character of `w₀ν`. This is the function `Mw w₀ ω ν f` of
  `KPEisensteinContinuationProperties`, for one `ω`. As `ν → 0` the height character tends to `1`
  pointwise, so `Ĩ f g` is the limit of `(∏_{α>0} L((ω|·|^ν)_α^n))^{-1} I_{w₀}(f_ν)(g)`, which is
  `Ĩ_{w₀}(f, ω)(g)` of Kazhdan and Patterson. The normalization of `Ĩ` is that of the residue `θ`
  in `IsKPExceptionalResidue`, with `Iw` in place of `Eis`. For `α = (i, j)`,
  `Λ i j (n(ν i - ν j))` is the completed L-function of `(ω|·|^ν)_α^n = χ_α ‖·‖^{n(ν_i - ν_j)}`.
- **The normalization of the L-functions.** `Λ i j` is in Tate's normalization. As explained on
  the page of `KPExceptionalResidueStatement`, the completed L-function of Kazhdan and Patterson is
  `π^{r₂}` times it, where `r₂` is the number of complex places of `K`. So their `θ` and their
  `Ĩ_{w₀}` are both `π^{-r₂ r(r-1)/2}` times the limits in the statement. Each of the four
  assertions holds for the pair of limits in the statement if and only if it holds for theirs.
- **Which `Eis` and `Iw`.** The statement holds for all `Eis`, `Iw` and `U` with the listed
  properties. Such functions exist by `KPEisensteinContinuationStatement` (with `Iw = Mw w₀ ω`).
  On `U` they are unique: a function meromorphic on `ℂʳ` is determined by its values on the open
  convergent range, as explained on the page of `KPEisensteinHolomorphyStatement`. So the
  statement concerns the continued Eisenstein series and the continued long intertwining
  integral.
- **The kernel and `V_θ`.** For `f ∈ 𝓕₀(ω)` the functions `θ f g` and `Ĩ f g` are limits of
  expressions linear in `f`. So `f ↦ θ f` and `f ↦ Ĩ f` are linear on `𝓕₀(ω)`, and by the residue
  statement and the equivariance clause both commute with right translations. The kernel clause
  says that they have the same kernel. Hence `θ f ↦ Ĩ f` is a well-defined bijection from the span
  `V_θ = {θ f : f ∈ 𝓕₀(ω)}` onto the image of `Ĩ`, and it commutes with right translations.
- **The constant term.** `θ f` is an automorphic form by the residue statement, so
  `borelConstantTerm` of `θ f` is the function `g ↦ ∫_{N(K) \ N(𝔸_K)} θ(ñ g, f) dn` for the
  measure of total mass `1` on the compact quotient. This is the formula of Kazhdan and Patterson on p. 114. Only the term of `w₀` in the constant
  term `∑_w I_w f_ν` of the Eisenstein series (Proposition II.1.2) survives the normalization, as
  described under the expected proof.

## Comparison with the sources

- Kazhdan and Patterson state Theorem II.2.1 (p. 118) as an isomorphism
  `(π_θ, V_θ) ≅ ⊗_v (π_{0,v}, V_0(ω_v))`, where the restricted tensor product is over `ℂ[μ_n(k)]`
  and `V_0(ω_v)` is the image of the local operator `I_{w₀} : V(ω'_v) → V(^{w₀}ω'_v)` of §I.2. The
  statement here is the global step: `V_θ` is isomorphic to the image of the global operator
  `Ĩ_{w₀}`, which follows from the four assertions as explained above. The passage from the image
  of `Ĩ_{w₀}` to the restricted tensor product of the local images is not stated. It uses the
  factorization of `Ĩ_{w₀}` in the second realization through the tensor product `N_{w₀}` of
  locally normalized operators (defined in step 1 of the expected proof): at the exceptional
  point, step 1 gives
  `Ĩ_{w₀}(f, ω) = ∏_{i<j} Z_k(1 + j − i)^{-1} · N_{w₀}(f_*) = Z_k(2)^{-(r-1)} Z_k(3)^{-(r-2)} ⋯ Z_k(r)^{-1} N_{w₀}(f_*)`
  with `Z_k(s) = L(‖·‖^s)`, and each local factor of `N_{w₀}` is a nonzero multiple of
  `I_{w₀,v}`. On p. 114 Kazhdan and Patterson print this factorization with
  `⊗_v I''_{w₀,v}(f_{*,v})` in place of `N_{w₀}(f_*)`. As printed, that formula is wrong by a
  nonzero scalar. By the definition on p. 112, `I''_{w,v}` is the locally normalized operator
  multiplied by `|n|_v^{-1/2} ε_v(χ_α, e_{0,v})` for each positive root `α` inverted by `w`. So,
  by the product formula for `n` and the global epsilon factor `ε(χ) = ∏_v ε_v(χ, e_{0,v})` of
  the functional equation `L(χ) = ε(χ) L(‖·‖χ^{-1})` on p. 111,
  `⊗_v I''_{w₀,v} = ∏_{i<j} ε(χ_{(i,j)}) · N_{w₀}`, where `χ_{(i,j)} = ω_{(i,j)}^n`. The correct
  identity in terms of `I''` therefore carries the further factor
  `∏_{i<j} ε(χ_{(i,j)})^{-1}`, with `χ_{(i,j)} = ‖·‖^{j−i}` at the exceptional point. For
  example, take `K = ℚ(i)`, `n = 1` and `r = 2`. Then `ε(‖·‖^s) = 4^{1/2 − s}`, since the
  discriminant of `ℚ(i)` is `−4`, so the factor is `ε(‖·‖)^{-1} = 2`. The spherical image of
  the long operator is nonzero by Proposition I.2.4, so the printed right-hand side is half of
  `Ĩ_{w₀}`. The scalar does not affect the comparison of images, and the statement makes no
  assertion about it. At a nonarchimedean place, `kpPrincipalSeriesIntertwinerImage` in
  `Langlands.Covering.KazhdanPatterson.KPExceptionalImageStatement` constructs the image of an
  intertwining map between principal series as a genuine smooth representation, and
  `KPExceptionalImageAtCover` there is the proposition that, for exceptional data, the image of
  the long intertwining integral is the irreducible socle of the target and the irreducible
  cosocle of the source, with normalized Borel Jacquet module the Weyl-twisted torus
  representation. The generic action of a cofinite restricted product of groups on a restricted
  tensor product of representations is in `Langlands.Representation.RestrictedTensor.Action`.
  The comparison of the image of `Ĩ_{w₀}`
  with the restricted tensor product of the local images, which is the remaining part of
  Theorem II.2.1, is outside the scope of this statement.
- Kazhdan and Patterson write `Ĩ_{w₀}` for holomorphic sections over a neighbourhood of `ω` and
  take the limit as `ω' → ω`. The statement uses the flat family through `f ∈ 𝓕₀(ω)`, parametrized
  by `ω' = ω|·|^ν`, and limits pointwise in `g`, as in `KPExceptionalResidueStatement`.
- Kazhdan and Patterson do not state the equivariance of `Ĩ_{w₀}` separately. It is needed for the
  isomorphism with the image to be one of representations, and it holds for the reason given in
  the expected proof.
- The theorem in the source holds over any global field containing the `n`-th roots of unity. The
  statement treats number fields only.

## The expected proof

Kazhdan and Patterson (p. 118) derive Theorem II.2.1 from the inner product formula of Theorem
II.1.4. The page of `KPExceptionalResidueStatement` records that this formula diverges as printed
for `n = 1`, `r = 2`. The following route avoids it.

1. **Holomorphy of the normalized operator.** For `w ∈ W` let
   `N_w = ⊗_v [∏_{α>0, wα<0} L_v(‖·‖ω_{α,v}^n) L_v(ω_{α,v}^n)^{-1} · I_{w,v}]` be the restricted
   tensor product of the locally normalized local intertwining operators. Kazhdan and Patterson's
   operator `I*_w` is the operator `I_w` of Proposition II.1.2 in the second realization. By the
   last display on p. 110, repeated as the first display on p. 112, it is the global Euler
   quotient times this tensor product:
   `I*_w = ∏_{α>0, wα<0} L(ω_α^n) L(‖·‖ω_α^n)^{-1} · N_w`. The quotient can have poles. At the
   exceptional point, for a positive root `α = (i, j)` the factor `L(ω_α^n)` is the completed
   Dedekind zeta function at `j − i`. So the zeta poles at `1` come from the simple roots `α`
   inverted by `w`. Every simple root is inverted by `w₀`. All positive roots are inverted by `w₀`, so
   `(∏_{α>0} L(ω_α^n))^{-1} I*_{w₀} = (∏_{α>0} L(‖·‖ω_α^n))^{-1} N_{w₀}`. At an exceptional point
   `ω_α^n = ‖·‖^{j-i}` for `α = (i, j)`. So at `ω|·|^ν` the factor `L(‖·‖ω_α^n)` is the completed
   Dedekind zeta function at `1 + (j - i) + n(ν_i - ν_j)`. These arguments have real part at
   least `2` at `ν = 0` and remain in `Re s > 1` in a sufficiently small neighbourhood of `0`,
   where the completed Dedekind zeta function is holomorphic and nonzero. The local normalized
   operators are holomorphic near the exceptional point, which lies in the open dominant chamber
   where the local integrals converge, and by Proposition I.2.4 almost all of them map the
   spherical vector to the spherical vector. So `N_{w₀}`, applied to any holomorphic family of
   sections, is holomorphic in `ν` near `0`. This gives the existence of `Ĩ`, and its value at `f`
   depends only on the value of the family at `0`. Since `I_{w₀}` commutes with right translations, and `R(h)` of the flat family through `f`
   is a holomorphic family with the same value at `0` as the flat family through `R(h) f`, the
   equivariance follows.
2. **The constant term.** By `KPEisensteinConstantTermStatement` and meromorphic continuation,
   the constant term of `Eis ν f` along the Borel subgroup is `∑_w ‖t‖^{wν} Mw w ω ν f` on `U`.
   After division by `∏_{α>0} L(ω_α^n)`, the term of `w` is `‖t‖^{wν}` times
   `∏_{α>0, wα<0} L(‖·‖ω_α^n)^{-1} · ∏_{α>0, wα>0} L(ω_α^n)^{-1} · N_w`: inverse shifted
   L-factors on the roots inverted by `w` and inverse unshifted L-factors on the other positive
   roots. The shifted factors are as in step 1. For a positive root `α = (i, j)` not inverted by
   `w`, `L(ω_α^n)^{-1}` at `ω|·|^ν` is the inverse of the completed Dedekind zeta function at
   `(j - i) + n(ν_i - ν_j)`, which is holomorphic near `ν = 0`. For a simple root
   `α = (i, i + 1)` it vanishes along `ν_i = ν_{i+1}`, because of the pole at `1`. For `w ≠ w₀`
   some simple root is not inverted by `w`, and `N_w` is holomorphic near `0` as in step 1. So
   the normalized term of `w` tends to `0`. The normalized Eisenstein series is holomorphic near `0` and the constant term integrates
   over a compact set, so the limit commutes with the constant term, and the constant term of `θ f`
   is `Ĩ f`.
3. **The kernel.** If `θ f = 0`, then `Ĩ f = 0` by step 2. Conversely, `θ f` is an automorphic form
   of moderate growth, and its cuspidal components along the standard parabolic subgroups
   `P' = M'U' ≠ B` vanish. Indeed, by Mœglin–Waldspurger II.1.7 (ii) the constant term along `U'`
   of an Eisenstein series induced from the Borel subgroup is a sum of Eisenstein series of `M'`
   induced from its Borel subgroup. For `M'` not a torus these are orthogonal to the cusp forms
   of `M'` (by unfolding in the convergent range, then by meromorphic continuation), and the
   normalized limit preserves this. Its cuspidal component
   along `B` is given by the constant term, which is `Ĩ f`. If `Ĩ f = 0`, all cuspidal components
   vanish and `θ f = 0` by Mœglin–Waldspurger Proposition I.3.4.

In the Library this needs the meromorphic continuation of the Eisenstein series and the
intertwining integrals, the factorization of the global intertwining integrals into local ones
with the unramified computation, the constant-term formula of `KPEisensteinConstantTermStatement`
for the continued series, the holomorphy of the local intertwining integrals in the dominant
chamber, and the vanishing criterion of Mœglin–Waldspurger I.3.4 for the cover.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
  page − 33. §II.1, printed p. 107 (PDF p. 74): the injective character `ε`. Printed p. 110 (PDF
  p. 77): Proposition II.1.2, the Grössencharacters `ω_α^n`, and in the last display the operator
  `I*_w`, which is `I_w` in the second realization, written as the global Euler quotient times
  the tensor product of locally normalized local operators. Printed p. 111 (PDF p. 78): the
  Hecke–Tate functional equation `L(ω) = ε(ω) L(‖·‖ω^{-1})` with the global epsilon factor as a
  product of local ones. Printed p. 112 (PDF p. 79): the first display repeats the formula for
  `I*_w`, and the next display and the definition below it introduce the local operators
  `I''_{w,v}`. Printed p. 113 (PDF p. 80): exceptional `ω` and the residue `θ(g, f₀)`. Printed
  p. 114 (PDF p. 81): the constant term `∫ θ(ng, f₀) dn = Ĩ_{w₀}(f₀, ω)(g)`, the definition of
  `Ĩ_{w₀}` and its factorization through `Z_k(s) = L(‖·‖^s)` and the local operators
  `I''_{w₀,v}`. As explained under the comparison with the sources, this printed factorization
  lacks the factor `∏_{i<j} ε(χ_{(i,j)})^{-1}`. §II.2, printed p. 118 (PDF p. 85): `V_θ`, `π_θ`
  and Theorem II.2.1 with its proof.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press, 1995, DOI 10.1017/CBO9780511470905. Source
  `moeglin-waldspurger-1995-cuspidal-components`: §I.3.4, p. 45, the cuspidal component along a
  standard parabolic subgroup and the Proposition that a function of moderate growth whose
  cuspidal components all vanish is zero almost everywhere. Source
  `moeglin-waldspurger-1995-eisenstein-definitions`: §II.1.7, Proposition, p. 92, the constant
  terms of Eisenstein series along standard parabolic subgroups.
- The completed Hecke L-functions follow Tate, *Number theoretic background*, Proc. Sympos. Pure
  Math. 33, Part II (1979), 3–26, DOI 10.1090/pspum/033.2/546607, as on the page of
  `KPExceptionalResidueStatement`. The normalization is that of
  `Langlands.Global.HeckeGlobalFunctionalEquationStatement`. The epsilon factor in the example of
  `ℚ(i)` comes from Tate's local functional equation and its dependence on the additive character
  and measure (§3.2, p. 13), and the global epsilon factor as the product of the local ones
  ((3.5.2)–(3.5.4), p. 16).
