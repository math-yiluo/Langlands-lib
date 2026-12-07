# The Whittaker criteria of Kazhdan and Patterson for the exceptional forms

The module `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCriteriaStatement` states Theorem
II.2.5 of Kazhdan and Patterson (§II.2, p. 122), with the conclusion of part (b) at the finite
places. The theorem compares the Whittaker coefficients of the residues `θ(·, f₀)` of the
Eisenstein series at an exceptional quasicharacter `ω` with the local Whittaker functionals on the
components `V₀(ω_v)` of the exceptional representation:

- (a) if `dim Wh(V₀(ω_v)) > 0` at every place `v` with `|n|_v = 1`, then the function `c` of
  Theorem II.2.2 is not zero; the Lean statement asserts that the Whittaker coefficient of the
  residues is not identically zero, the form in which the source proves (a);
- (b) if `dim Wh(V₀(ω_v)) = 1` at every place `v` with `|n|_v = 1`, then
  `dim Wh(V₀(ω_v)) = 1` at every place `v`; the Lean statement asserts this at every finite place.

The statement is the proposition `Langlands.KazhdanPatterson.KPThetaWhittakerCriteriaStatement`.
It is not proved here.

## Setting

The global setting is that of `Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement`
and `Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement`, whose pages describe it in
detail, with the general linear group of rank `r + 1`. `K` is a number field and `n` a positive
integer, with a primitive `n`-th root of unity in `K` (`hζ`). The cover is
`D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, an extension of
`GL_{r+1}(𝔸_K)` by `μ_n(K)` built from the Hilbert symbol of Kazhdan and Patterson with parameter
`c`. Under the premises `hcoeff` and `hTor` it has the rational lift
`σ = WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor`. The premises
`hOpen` and `hπ` concern the topologies of the local extensions, and `ε : μ_n(K) →* ℂˣ` is an
injective character. The statement also assumes `CompactSpace (AdeleQuotient K)`, which the Haar
probability measures of the Whittaker averages use, as in
`Langlands.Covering.KazhdanPatterson.KPThetaWhittakerStatement`; it holds for every number field by
`Langlands.Global.compactSpace_adeleQuotient`.

The rank is written `r + 1` because the local spaces of Whittaker functionals
`kpWhittakerFunctionals` are defined for covers of `GL_{r+1}`. The statement therefore covers the
groups `GL_m` with `m ≥ 1`.

At a finite place `v`, `K_v` is the completion `(HeightOneSpectrum.adicAbv K v).Completion`,
`σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ` is the cocycle of the local theory,
`e_v = WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs` is the isomorphism from the
factor at `v` of the adelic cover, `j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding` is the
inclusion of the local cover into the adelic cover, and `ε_v = kpFinitePlaceCoefficientCharacter
hζ v ε hε` is the faithful character `ε ∘ ι_v⁻¹` of `μ_n(K_v)`
(`Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement`).

## The definitions

- `KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v p` says that the dimension of the
  space of Whittaker functionals on every realization of `V₀(ω_v)` satisfies the condition
  `p : Cardinal → Prop`. A realization is given by the data of `KPThetaFiniteComponentProperties`:
  local splitting data `D_v` for `σ_v` whose topology makes `e_v` a homeomorphism; inducing data
  `P : KPPrincipalSeriesCharacter σ_v D_v ε_v` whose central character agrees with `ω` through
  `j_v` at the central `z` with `j_v z ∈ kpPowerCenterPreimage D c`; a lift `g` of the longest
  permutation `w₀ = Fin.revPerm`; a Haar measure `μ` on `kpIntertwiningSubgroup`; and an
  intertwiner `I` with `HasKPIntertwiningIntegral`. Its image
  `kpPrincipalSeriesIntertwinerImage _ I` is `V₀(ω_v) = Im(I_{w₀})`. For every
  `ψ : UnitaryAdditiveCharacter K_v`, the condition `p` must hold for
  `Module.rank ℂ (kpWhittakerFunctionals σ_v D_v _ ψ V₀(ω_v))`. The space `kpWhittakerFunctionals`
  consists of the linear forms `ℓ` with `ℓ(π(u) x) = ψ(∑ᵢ u_{i,i+1}) ℓ(x)` for `u` in the lift of
  the upper unipotent subgroup given by `D_v`.
- `KPThetaWhittakerCriteriaProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ` is the assertion
  below for the cover `D` with the lift `σ`.

## The statement

`KPThetaWhittakerCriteriaProperties` takes the data of `KPExceptionalResidueProperties`: an
exceptional quasicharacter `ω` of `kpPowerCenterPreimage D c` extending `ε`, with real exponent
`l`; root Hecke characters `χ i j` with completed L-functions `Λ i j`; a function `Eis` that equals
the Eisenstein series on the dominant cone and is meromorphic with domain of holomorphy `U`; and a
residue `θ` of `Eis` at `0` on `𝓕₀(ω) = kpEisensteinSections D c σ hOpen hπ _ hσ ω`
(`IsKPExceptionalResidue`). It asserts the conjunction of two implications.

- (a) Suppose that `KPFinitePlaceWhittakerRankSatisfies … ω v (0 < ·)` holds at every finite
  place `v` with `HeightOneSpectrum.adicAbv K v n = 1`. Let `ψ : AddChar (Adeles K) Circle` be
  continuous, trivial on `K` and not trivial. Then some `f₀ ∈ 𝓕₀(ω)` has
  `borelWhittakerCoefficient U' ψ (θ f₀) ≠ 0`, where `U'` is the family
  `kpNumberFieldUnipotentLiftFamily` of lifts of the unipotent radicals and the functions are
  compared on the whole cover.
- (b) Suppose that `KPFinitePlaceWhittakerRankSatisfies … ω v (· = 1)` holds at every finite place
  `v` with `HeightOneSpectrum.adicAbv K v n = 1`. Then it holds at every finite place `v`.

`borelWhittakerCoefficient U' ψ φ` is the Whittaker coefficient
`e ↦ ∫_{N(K) \ N(𝔸_K)} φ(ñ e) ψ̄(∑ᵢ n_{i,i+1}) dn` for the Haar probability measure, computed as
iterated averages over the lifted block radicals
(`Langlands.Covering.KazhdanPatterson.KPThetaWhittakerStatement`).

`KPThetaWhittakerCriteriaStatement` asserts `KPThetaWhittakerCriteriaProperties` for the cover
built from the Hilbert symbol of Kazhdan and Patterson, with every `r`, `c`, every set of Steinberg
data satisfying the defect premise `hcoeff`, and every injective `ε`. The hypotheses on these data
are those of `KPThetaFiniteComponentStatement`.

## Reading of the statement

- **The local components.** By Theorem II.2.1 (p. 118) the `v`-th factor of the exceptional
  representation `V_θ` is `V₀(ω_v) ≅ Im(I_{w₀} : V(ω'_v) → V(^{w₀}ω'_v))`, the representation that
  `KPFinitePlaceWhittakerRankSatisfies` realizes. The class of `V(ω'_v)` depends only on `ω_v`
  (§I.1, p. 58), and so does the class of `V₀(ω'_v)` (§I.2, p. 73). The dimension of the space of
  Whittaker functionals does not depend on the nontrivial character `ψ` either: two such characters
  of `N` are conjugate under the torus, and conjugation by a lift of a torus element carries the
  Whittaker functionals for one character to those for the other. Realizations exist. The
  factor at `v` of the adelic cover is a totally disconnected, locally compact group on which the
  projection is a local homeomorphism (`hπ`), so a compact open subgroup that maps isomorphically
  onto an open subgroup of `GL_{r+1}(K_v)` gives local splitting data whose topology is the
  transported one. Over these there are a principal series with the given central character, a
  lift of `w₀`, a Haar measure, and the standard integral, which converges absolutely at an
  exceptional character (§I.2). So the
  condition "for every realization and every `ψ`" says the same as the source's condition on
  `dim Wh(V₀(ω_v))`. The
  guard on the central character is that of `KPThetaFiniteComponentProperties`. Its page explains
  why, under `hcoeff`, the guard holds at every central element, so that the condition on `P` is
  equality on the whole centre.
- **The places with `|n|_v = 1`.** For a finite place `v`, `HeightOneSpectrum.adicAbv K v n = 1`
  says that `v` does not divide `n`; this is the set `kpNumberFieldTamePlaces`. The source also
  quantifies over the archimedean places with `|n|_v = 1`. There are none when `n ≥ 2`. When `n = 1`
  the cover splits, `V₀(ω_v)` is a character of `GL_{r+1}(K_v)`, and for `r ≥ 1` it has no nonzero
  Whittaker functional, since `ψ` is nontrivial on the unipotent subgroup. Then the hypotheses of
  (a) and (b) fail at every finite place, in the source and here. For `r = 0` the unipotent subgroup
  is trivial and every place satisfies them. So dropping the archimedean places from the
  hypotheses does not change the statement.
- **Part (a) and the function `c`.** The source states (a) as `c ≠ 0`, for the function `c` of
  Theorem II.2.2 (p. 120), which lies in the space `U⁰(ω)` of functions on the covered adelic torus.
  The proof (pp. 123–125) passes to an `S`-arithmetic group and shows that for at least one `d`
  and one `f ∈ V_{0,S}` the integral of `\overline{e_d(n)} θ(π₀(n) f)` over
  `N*_{+,S} ∩ Γ*_S \ N*_{+,S}` is nonzero. Here `e_d(n) = e₀(∑ᵢ d_{i+1} n_{i,i+1})` with
  `dᵢ ∈ 𝔇^{-1} − {0} ⊂ K^×`. The source concludes (p. 125): "On translating this back into terms
  of the group G̃_A one sees that the "e-th Fourier coefficient" is not identically zero. This is
  what we had to prove." The translation uses that a rational diagonal matrix conjugates `e_d` to
  `e` and that `θ(·, f₀)` is left invariant under the lifted rational points. The Lean conclusion
  is this assertion, for every admissible `ψ`. It implies `c ≠ 0`. By Theorem II.2.2, in the
  corrected form stated in `KPThetaWhittakerStatement`, the value at `1` of the coefficient of
  `θ(·, f₀)` is a limit of sums weighted by `c` when `f₀` comes from a pure tensor, and these `f₀`
  span `𝓕₀(ω)`. Moreover `θ` commutes with right translations (`KPExceptionalResidueStatement`).
  So if `c` were zero, every coefficient would vanish identically.
- **Part (b).** The source concludes `dim Wh(V₀(ω_v)) = 1` at every place. The Lean conclusion is
  stated at the finite places, where `KPFinitePlaceWhittakerRankSatisfies` realizes `V₀(ω_v)`;
  this file asserts nothing at the archimedean places. At the places with `|n|_v = 1` it is the hypothesis. The content is at the places
  dividing `n`.
- **The residues.** Both parts take a residue `θ` of a continued Eisenstein series `Eis` as data,
  as `KPExceptionalResidueStatement`, `KPThetaFiniteComponentStatement` and
  `KPThetaWhittakerStatement` do. The conclusion of (b) does not involve `θ`. By
  `KPExceptionalResidueStatement` a residue exists for every `Eis` with the stated properties. The
  data are those of Theorem II.2.5, where `θ` and `V_θ` are fixed before the theorem.

## Comparison with the sources

- Kazhdan and Patterson state Theorem II.2.5 for `GL_r` over a number field `k` with
  `Card(μ_n(k)) = n`, with the Hilbert symbol fixed in §0.1. Here the cover is the one built in the
  Library from their Hilbert symbol, under the premise `hcoeff`, as in the other global statements.
- The source's hypotheses and the conclusion of (b) range over all places, including the archimedean
  ones. The Lean statement restricts the conclusion of (b) to the finite places, and the
  hypotheses to the finite places, which by the reading above loses nothing.
- The Lean conclusion of (a) is the reformulation proved on p. 125, which implies the printed
  `c ≠ 0`.
- The remark after Theorem II.2.2 (p. 120) says that `U⁰(ω)` is one-dimensional exactly when
  `dim Wh(V₀(ω_v)) = 1` at every place. With part (b), the function `c` is then determined up to a
  constant by local data (Remark 3 after Corollary II.2.6, p. 127). This consequence is not stated
  here.
- Corollary II.2.6 (p. 127), the local consequence of Theorem II.2.5 and Theorem I.3.5, is
  `Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceStatement`.

## The expected proof

The source proves the theorem with the ideas of Gelfand and Kazhdan (its reference [13]) and the
Fourier expansion of Piatetski-Shapiro (its reference [40], Theorem 1), on pp. 122–127.

1. **Local filtration.** At a finite place, the restriction of `V₀` to the lift of the mirabolic
   subgroup `P` (the matrices with last row `(0, …, 0, 1)`) has a filtration whose last piece
   `V_{r-1}` is `ind(ε × e) ⊗ r(V₀)`, where `r(V₀)` is the twisted Jacquet module, finite
   dimensional and nonzero exactly when `Wh(V₀) ≠ 0` (p. 123). The piece `V_{r-1}` is cuspidal along
   every unipotent radical of a parabolic subgroup contained in `P`.
2. **Part (a).** Pass to the `S`-arithmetic group `Γ_S` (pp. 123–124), using strong
   approximation, for a large finite set `S` consisting of the archimedean places and of finite
   places with `|n|_v = 1`; at the places dividing `n` outside `S` one works with vectors fixed by
   congruence subgroups. The cuspidal pieces `T_v` at the places of `S` are nonzero: at the finite
   places by the hypothesis, and at the archimedean places because the hypothesis, Theorem I.3.5
   and Theorem I.6.5 give `dim Wh(V₀,v) = 1` there (p. 123). If all the coefficients of `θ`
   for the characters `e_d` vanished, the Fourier expansion of `p ↦ θ(π₀(p) f)` along the mirabolic subgroup, for
   `f` in `⊗_{v ∈ S} T_v`, would show that `θ` vanishes on these pieces and their translates
   (p. 125). Their span is invariant, so `θ` would vanish, which is false.
3. **Part (b).** Let `S` be the set of places with `|n|_v < 1`. Away from `S` the Whittaker spaces
   are one-dimensional. Part (a) and the Fourier expansion give a factorization
   `λ(x ⊗ y) = ⟨λ_S, x⟩ ⟨λ^S, y⟩` (p. 126). If `dim Wh(V_{0,S}) > 1`, a functional orthogonal to
   `λ_S` produces a proper nonzero invariant subspace of `V_θ`, contradicting its irreducibility
   (p. 127).

In the Library this needs the theory of the mirabolic filtration for the local covers, the
`S`-arithmetic reduction, the Fourier expansion along the mirabolic subgroup, and the
irreducibility of `V_θ`.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
  page − 33.
  - §II.2, printed p. 118 (PDF p. 85): Theorem II.2.1, the characters `e₀` and `e`, the Whittaker
    spaces `Wh_v`.
  - Printed pp. 119–120 (PDF pp. 86–87): the functions `c_S` and `c`, the spaces `U(ω)` and
    `U⁰(ω)`, Theorem II.2.2, the remark on `dim U⁰(ω)` and on `c ≠ 0`.
  - Printed p. 122 (PDF p. 89): Theorem II.2.5.
  - Printed pp. 122–127 (PDF pp. 89–94): its proof; p. 123 (PDF p. 90): the mirabolic filtration;
    p. 125 (PDF p. 92): the reformulation of (a) as the non-vanishing of the `e`-th Fourier coefficient; pp. 126–127
    (PDF pp. 93–94): part (b).
  - Printed p. 127 (PDF p. 94): Corollary II.2.6 and Remarks 1–3.
  - §I.1, printed p. 58 (PDF p. 25), and §I.2, printed p. 73 (PDF p. 40): the classes of `V(ω')`
    and `V₀(ω')` depend only on `ω`.
  - §I.3, printed p. 79 (PDF p. 46): Theorem I.3.5 and Corollary I.3.6.
- The local covers at the finite places are those of
  `Langlands.Covering.KazhdanPatterson.KPFinitePlaceLocalCover` (§0.2, p. 49, of the same source).
