# Nonvanishing of the exceptional residue from the constant term

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalResidueNonvanishingReduction` proves
that the nonvanishing of the residue of the Kazhdan–Patterson Eisenstein series at an exceptional
point (`KPExceptionalResidueNonvanishingStatement`) follows from three statements of the Library:

- `KPExceptionalGlobalKernelStatement`: the normalized long intertwining operator `Ĩ_{w₀}` exists,
  is the constant term of the residue `θ` (Kazhdan–Patterson, §II.1, p. 114), and `θ f = 0`
  exactly when `Ĩ f = 0`;
- `KPEisensteinContinuationStatement`: the meromorphic continuation of the intertwining integrals;
- `KPExceptionalLongIntertwinerNonvanishingStatement`: `Ĩ f ≠ 0` for some `f ∈ 𝓕₀(ω)`.

The continuation input can be weakened to `KPLongIntertwiningContinuationProperties` for
fixed cover data. The pages of these modules and of `KPExceptionalResidueNonvanishingStatement`
describe the setting and the notation.

## Declarations

- `exists_ne_zero_of_isKPExceptionalResidue_of_longContinuation` works on a cover given by
  restricted-product cocycle data `D` with `CompactSpace (AdeleQuotient K)`, a lift `σ` of the
  rational points, a character `ε` of the coefficients and a measure `μ` on `𝔸_K`. It assumes
  `KPExceptionalGlobalKernelProperties`, `KPLongIntertwiningContinuationProperties` and
  `KPExceptionalLongIntertwinerNonvanishingProperties` for the same data. Let `ω` be an
  exceptional quasicharacter with real exponent `l`, with root characters `χ i j` and completed
  L-functions `Λ i j`, let `Eis` and `U` agree with `kpEisensteinSeries` on the flat families in
  the convergent range, with `ν ↦ Eis ν f g` meromorphic with domain of holomorphy `U`, and let `θ`
  satisfy `IsKPExceptionalResidue D 𝓕₀(ω) Λ Eis U θ`. Then `θ f ≠ 0` for some `f ∈ 𝓕₀(ω)`.
- `exists_ne_zero_of_isKPExceptionalResidue` derives the same result with
  `KPEisensteinContinuationProperties` as the continuation hypothesis.
- `KPExceptionalResidueNonvanishingReduction` is the proposition that
  `KPExceptionalGlobalKernelStatement`, `KPEisensteinContinuationStatement` and
  `KPExceptionalLongIntertwinerNonvanishingStatement` together imply
  `KPExceptionalResidueNonvanishingStatement`, all at the same universe level.
- `kpExceptionalResidueNonvanishingReduction` proves that proposition.

## The proof

The proof of `exists_ne_zero_of_isKPExceptionalResidue_of_longContinuation` uses the common
domain of the two meromorphic families.

1. The continuation hypothesis gives `Iw` for the longest permutation and its common holomorphy
   domain `UC`. It provides the chamber formula required by the kernel comparison and the
   nonvanishing hypothesis. Applying meromorphicity to `f = 0` and `g = 1` shows that `UC` is open
   and dense.
2. Let `U' = U ∩ UC`. A private lemma restricts meromorphicity to the intersection of the original
   domain with any open dense set. The intersection is open and dense, and both holomorphy and
   the local quotient representations restrict. So
   `ν ↦ Eis ν f g` and `ν ↦ Iw ν f g` are both meromorphic with domain `U'` (for `Iw`, `U` is open
   and dense by the meromorphy of `Eis`).
3. The residue `θ` is a limit along `ν → 0` through the points of `U` where the L-functions are
   analytic. Restricting to `U'` gives a smaller filter (`nhdsWithin_mono`), so `θ` is also the
   residue for the domain `U'`.
4. `KPExceptionalGlobalKernelProperties`, applied to `Eis`, `Iw` and `U'`, gives an `Ĩ` with
   `IsKPExceptionalResidue D 𝓕₀(ω) Λ Iw U' Ĩ` and, for this `θ` and `Ĩ`, the implication
   `θ f = 0 → Ĩ f = 0` (one direction of the kernel assertion).
5. `KPExceptionalLongIntertwinerNonvanishingProperties`, applied to `Iw`, `U'` and `Ĩ`, gives an
   `f ∈ 𝓕₀(ω)` with `Ĩ f ≠ 0`. Then `θ f ≠ 0` by the kernel implication.

In `kpExceptionalResidueNonvanishingReduction`, each hypothesis applies to every additive Haar
measure `μ` on `𝔸_K` with `IsCovolumeOneAdeleHaar μ`. The proof takes `μ = adeleCovolumeHaar K`, which has this
property by `isCovolumeOneAdeleHaar_adeleCovolumeHaar` (module
`Langlands.Covering.AdeleCovolumeHaar`), and the instance `CompactSpace (AdeleQuotient K)` from
`compactSpace_adeleQuotient K` (module `Langlands.Global.AdeleQuotientCompactProof`). It then
applies `exists_ne_zero_of_isKPExceptionalResidue` to the Kazhdan–Patterson cover with the
instances of the three statements.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
  page − 33. §II.1, printed pp. 113–114 (PDF pp. 80–81): the residue `θ(g, f₀)` at an exceptional
  `ω`, its constant term `Ĩ_{w₀}(f₀, ω)` and the factorization of `Ĩ_{w₀}`. The argument of the
  module, nonvanishing of `θ` from the nonvanishing of its constant term, is the one implicit in
  §II.1–II.2.
