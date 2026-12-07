# The residue map of Kazhdan and Patterson factors locally through the image of the intertwining integral

The proposition `Langlands.KazhdanPatterson.KPExceptionalResidueLocalFactorizationStatement`
expresses a one-place consequence of the global argument for Theorem II.2.1 of Kazhdan and
Patterson (§II.2, p. 118). At a finite place `v`, the Eisenstein section space `𝓕₀(ω)` is spanned
by the ranges of linear maps `T : V(P) → 𝓕₀(ω)` from the local principal series that intertwine
with right translation by the local cover. For each map in the family, `θ (T x) = 0` whenever
the standard intertwining integral `I : V(P) → V(^{w₀}P)` vanishes on `x`.

## Setting

The setting is that of `Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement`. It
uses the number field `K` with a primitive `n`-th root of unity (`hζ`), the
cover `D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` of `GL_r(𝔸_K)` built
from the supplied Steinberg data, the rational lift `σ`, the topologies on the local
extensions with `hOpen` and `hπ`, and the injective character `ε : μ_n(K) →* ℂˣ`. At a finite place
`v`, `σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ` is the local cover,
`ε_v = kpFinitePlaceCoefficientCharacter hζ v ε hε` the faithful character of `μ_n(K_v)`, and
`j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs` the inclusion of the
extension of `σ_v` into the adelic cover.

## The definitions

- `rightTranslationIntertwiners ρ j W` is, for a representation `ρ` of a group `G` on a complex
  vector space `V`, a homomorphism `j : G →* X` and a subspace `W` of the functions `X → ℂ`, the set
  of linear maps `T : V → (X → ℂ)` with values in `W` such that `T (ρ g x) = R(j g) (T x)` for all
  `g` and `x`, where `R(h) φ = (y ↦ φ (y h))` is `Whittaker.rightTranslation`. It is the set `Hom`
  in the body of `IsRightTranslationIsotypic`: by definition, `IsRightTranslationIsotypic ρ j W`
  says that some map in `rightTranslationIntertwiners ρ j W` is nonzero and that `W` lies in the
  supremum of their ranges.

## The statement

`KPExceptionalResidueLocalFactorizationProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε` has the
hypotheses of `KPThetaFiniteComponentProperties` in the same order. They are the quasicharacter `ω`
with `IsKPEisensteinCharacter`, `IsKPEisensteinExponent` (real exponent `l`) and
`IsKPAdelicExceptionalCharacter`; root characters `χ i j` with completed L-functions `Λ i j`; `Eis`
and `U` with the defining properties of the continued Eisenstein series on
`𝓕₀(ω) = kpEisensteinSections D c σ hOpen hπ hA hσ ω`; a residue `θ` of `Eis` at `0` on `𝓕₀(ω)`
(`IsKPExceptionalResidue`); a finite place `v`; local splitting data `D_v` making
`WeilHilbertSymbol.kpFinitePlaceCoverEquiv` a homeomorphism; inducing data
`P : KPPrincipalSeriesCharacter σ_v D_v ε_v` whose central character agrees with `ω` through `j_v`
(with the same guard as in `KPThetaFiniteComponentProperties`); a lift `g` of the permutation matrix
of `w₀ = Fin.revPerm`; a Haar measure `μ` on `kpIntertwiningSubgroup σ_v D_v _ g`; and an
intertwining map `I` from the principal series of `P` to that of `P.weylTwist hg` with
`HasKPIntertwiningIntegral _ P hg μ I`. The conclusion is

`𝓕₀(ω) ≤ ⨆ T ∈ {T ∈ rightTranslationIntertwiners (P.principalSeries _).obj.representation j_v 𝓕₀(ω) | ∀ x, I x = 0 → θ (T x) = 0}, LinearMap.range T`.

`KPExceptionalResidueLocalFactorizationStatement` asserts these properties for every `K`, `n`, `hζ`,
`r`, `c`, `hc`, `ρ`, `J`, `hJ`, `s`, `hs`, `hcoeff`, `hTor`, every choice of topologies with `hOpen`
and `hπ`, and every injective `ε`, with the rational lift
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and its projection identity, exactly as
`KPThetaFiniteComponentStatement`.

## Derivation from the global argument

Use the right-equivariant change to the second inducing realization in §II.1, pp. 108–109, and
group the variables into `v` and the places away from `v`. A finite-level section is invariant
on the right under some compact open subgroup `L_v` of the covered maximal compact `K̃_v`.

In the local scalar model the left covariance is under `B′_v = H̃_{*,v} N_v^*`, where
`H̃_{*,v}` is a maximal abelian subgroup of the covered diagonal torus `H̃_v`. It contains the
centre of `H̃_v`, which contains the lifts of coordinatewise `n`-th powers by the torus
commutator formula (§0.3, pp. 55–56). The quotient of `K_vˣ` by its `n`-th powers is finite
(Lemma 0.3.2, p. 56), so `H̃_{*,v} \ H̃_v` is finite. For representatives `η` of these cosets,
Iwasawa decomposition for the full covered Borel gives `G̃_v = ⋃_η B′_v η K̃_v`, as in the
proof of Lemma I.1.3 (p. 60). Hence the `L_v`-fixed scalar sections embed by restriction into
the product over `η` of the function spaces on the finite set `K̃_v / L_v`.

For each value of the variables away from `v`, expand the local section in a basis of this
finite-dimensional space of `L_v`-fixed scalar sections. Its coordinate functionals are finite
linear combinations of evaluations at points `η k`. The coefficients are therefore sections
away from `v` with joint smoothness at infinity and finite level at the remaining finite places.

For each such coefficient section `y`, the map `T_y(x) = x ⊗ y` in the second realization is
linear and equivariant at `v`, with the tensor interpreted over the common central coefficients.
Transport back to `𝓕₀(ω)` gives the maps in the conclusion, using the comparison of principal
series with `V(P)` below. The finite expansion for each section gives the spanning inequality.

On these grouped tensors the factorization of Proposition II.1.2 (p. 110) follows by Fubini in
the chamber of absolute convergence. The long integral over the adelic unipotent group is the
product of the integral at `v` and the integral over the remaining places. Continue with the
global normalizing factor included in the away-from-`v` operator. Choose a flat local section
and a target evaluation where the value of its long integral is nonzero at the
exceptional point. Dividing the continued normalized global operator at this test section and
evaluation by the corresponding local value continues the normalized factor away from `v`.
The local integral is holomorphic near the exceptional point, so the divisor is nonzero there
after shrinking the neighbourhood. Taking the normalized limit of p. 114 then gives
`Ĩ_{w₀} (T_y x) = I x ⊗ Ĩ^v y` up to the nonzero scalar from the choice of local operator.

Thus `I x = 0` gives `Ĩ_{w₀} (T_y x) = 0`. The further implication `θ (T_y x) = 0` uses the
kernel direction of `KPExceptionalGlobalKernelStatement`. The Borel constant-term formula on
p. 114 identifies the constant term with `Ĩ_{w₀}`. On p. 118 Kazhdan and Patterson invoke the
Maass–Selberg formula of Theorem II.1.4 to obtain the kernel implication. The page of
`KPExceptionalGlobalKernelStatement` explains the issue with the formula as printed and
describes a kernel argument through the cuspidal components.

With linearity on sections and right-translation equivariance of `θ`, each map `T` in the family
induces `I x ↦ θ (T x)` from the image of `I` to `V_θ`. Their ranges span `V_θ`. Nonvanishing of
`θ` supplies a nonzero such map, yielding the isotypy conclusion of `KPThetaFiniteComponentStatement`.

## Comparison with the sources

- The proposition uses `hcoeff` for the Hilbert-symbol cover of the source. Its inducing datum
  `P` has the same central-character condition as in `KPThetaFiniteComponentProperties`, guarded
  by `j_v z ∈ kpPowerCenterPreimage D c`. The comparison of the local models and the resulting
  match on the centre in the Hilbert-symbol setting are described on the
  `KPThetaFiniteComponentStatement` page.
- In the source the principal series `V(ω'_v)` depends up to isomorphism only on `ω_v` (§I.1,
  p. 58). Transport of the long operator between inducing data uses the bound of one on the
  intertwiner dimension at the regular exceptional character (Proposition I.2.2, pp. 61–62)
  and nonvanishing of the long operator (Theorem I.2.9, p. 72). At fixed inducing datum a new
  Haar measure or lift of `w₀` rescales the operator by a nonzero scalar and preserves its kernel.
- The epsilon-factor scalar omitted in the display on p. 114 and the normalization difference
  at complex places have nonzero values in the factorization used here. The kernel comparison
  therefore uses the same zero condition. Both conventions are explained on the
  `KPExceptionalGlobalKernelStatement` page.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. The retained source is `kazhdan-patterson-1984-metaplectic-forms`,
  SHA-256 `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
  Subtract 33 from printed page numbers for the PDF pages. Section II.1 has the two inducing
  realizations on pp. 108–109, the long integral and its factorization in Proposition II.1.2
  on p. 110, and the residue, constant term and normalized factorization on
  pp. 113–114. Section II.2 gives Theorem II.2.1 and its proof on p. 118. The finite torus
  quotient and scalar compact restrictions use §0.3, pp. 55–56, and §I.1, pp. 58–60. The
  comparison of long operators uses §I.2, pp. 61–62 and 72. [Published article](https://pmihes.centre-mersenne.org/articles/10.1007/BF02698770/)
