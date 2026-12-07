# Nonvanishing of the Kazhdan–Patterson exceptional residue

The proposition `Langlands.KazhdanPatterson.KPExceptionalResidueNonvanishingStatement` expresses
a consequence of the constant-term formula on p. 114 of Kazhdan and Patterson. For each residue
map `θ` at an exceptional quasicharacter `ω`, there is a section `f ∈ 𝓕₀(ω)` with `θ f ≠ 0`.
Thus the span of the residues, `V_θ`, is nonzero.

## Setting

The setting is that of `Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement`. It
uses the number field `K` with a primitive `n`-th root of unity (`hζ`), the
cover `D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` of `GL_r(𝔸_K)` built
from the supplied Steinberg data, the rational lift `σ`, the topologies on the local
extensions with `hOpen` and `hπ`, and a character `ε : μ_n(K) →* ℂˣ`.

## The statement

`KPExceptionalResidueNonvanishingProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε` has the hypotheses
of `KPExceptionalResidueProperties` for this cover, followed by a residue. Let `ω` be a
quasicharacter of `kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter`, real exponent `l`
(`IsKPEisensteinExponent`) and `IsKPAdelicExceptionalCharacter`. Let `χ i j` be its root characters
(`IsKPRootPowerHeckeCharacter` for `i < j`) and `Λ i j` their completed L-functions
(`HeckeCharacter.IsCompletedLFunction`). Let `Eis` be equal, for exponents in the range
`IsKPEisensteinDominant`, to `kpEisensteinSeries D σ` of the flat families (`IsFlatBorelFamily`)
through the sections of `𝓕₀(ω) = kpEisensteinSections D c σ hOpen hπ hA hσ ω`, where `hA` is the
proof that the `n`-th roots of unity are killed by `n`, and let `Eis` be meromorphic in `ν` on `U`.
Let `θ` satisfy `IsKPExceptionalResidue D 𝓕₀(ω) Λ Eis U θ`. Then

`∃ f ∈ 𝓕₀(ω), θ f ≠ 0`.

`KPExceptionalResidueNonvanishingStatement` asserts these properties for every `K`, `n`, `hζ`, `r`,
`c`, `hc`, `ρ`, `J`, `hJ`, `s`, `hs`, `hcoeff`, `hTor`, every choice of topologies with `hOpen` and
`hπ`, and every injective `ε`, with the rational lift
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and its projection identity. The premise
`hcoeff` gives the Hilbert-symbol cover of the source. These are the outer hypotheses of
`KPExceptionalResidueStatement`, which asserts that a residue `θ` exists.

## Derivation from the constant term

The discussion of the exceptional residue on pp. 113–114 identifies its Borel constant term
with the normalized long operator `Ĩ_{w₀} f`. In the second realization of `𝓕₀(ω)`, choose a pure
tensor of sections with nonzero local images. At almost all finite places use the spherical
vector, sent to the target spherical vector by the locally normalized operator (Proposition I.2.4,
p. 63, and p. 111). At the remaining finite places use nonvanishing of the long operator
(Theorem I.2.9, p. 72), and at the archimedean places use Theorem I.6.4 (p. 104), with convergence
as in I.6.1 (p. 102).

At the exceptional point the factor outside this tensor product is a product of inverse completed
Dedekind zeta values at `1 + j − i ≥ 2`. These values are finite and nonzero. The epsilon-factor
correction for the convention printed on p. 114 also has nonzero value, as explained on the
`KPExceptionalGlobalKernelStatement` page. The chosen section therefore has `Ĩ_{w₀} f ≠ 0`.
Since the constant term of the zero function is zero, `θ f ≠ 0`.

Two residue maps satisfying `IsKPExceptionalResidue` agree on `𝓕₀(ω)` by uniqueness of the pointwise
limit on the filter of `neBot_nhdsWithin_kpExceptionalResidueDomain`, using density of `U` and
meromorphicity of the `Λ i j`. With linearity on sections, right-translation equivariance from
`KPExceptionalResidueStatement`, and `KPExceptionalResidueLocalFactorizationStatement`, the
nonvanishing gives the nonzero map required by the isotypy assertion of Theorem II.2.1 (p. 118).

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. The retained source is `kazhdan-patterson-1984-metaplectic-forms`,
  SHA-256 `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
  Subtract 33 from printed page numbers for the PDF pages. Section II.1 has the sections on
  pp. 108–109, the spherical normalization on p. 111, and the residue, constant term and
  factorization on pp. 113–114. Sections I.2 and I.6 give the local results cited above.
  Section II.2 gives Theorem II.2.1 on p. 118. [Published article](https://pmihes.centre-mersenne.org/articles/10.1007/BF02698770/)
