# Reduction of the local factorization of the residue map to the normalized long operator

`KPExceptionalResidueLocalFactorizationStatement` (module
`Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationStatement`) is a
one-place consequence of the argument of Kazhdan and Patterson for Theorem II.2.1 (*Metaplectic
forms*, Publ. Math. IHÉS 59 (1984), §II.1, p. 114, and §II.2, p. 118). Let `v` be a finite place
and `ω` an exceptional quasicharacter. Then the space `𝓕₀(ω)` of sections is spanned by the ranges
of the maps `T : V(P) → 𝓕₀(ω)` that intertwine the local principal series with right translation
through `j_v` and satisfy `θ (T x) = 0` whenever `I x = 0`. Here `θ` is the residue of the
Eisenstein series and `I` is the local long intertwining integral.

The argument of Kazhdan and Patterson passes through the normalized long intertwining operator
`Ĩ_{w₀}(f, ω) = lim_{ω' → ω} (∏_{α>0} L((ω')_α^n))^{-1} I_{w₀}(f, ω')` of p. 114, and uses two facts
about it.

* It factors at `v` through the local long intertwining integral. This is
  `KPExceptionalLongResidueLocalFactorizationStatement` (module
  `Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationStatement`): the
  spanning assertion of the target with `θ` replaced by `Ĩ_{w₀}`.
* On `𝓕₀(ω)` it has the same kernel as `θ`. This is the last conjunct of
  `KPExceptionalGlobalKernelStatement`: `θ f = 0 ↔ Ĩ f = 0` for `f ∈ 𝓕₀(ω)`.

Both statements are about a continued long intertwining integral `Iw` with a domain of
holomorphy `U`. `KPEisensteinContinuationStatement` supplies one.

This module proves that the three statements imply
`KPExceptionalResidueLocalFactorizationStatement`. It does not prove any of the three.

## Declarations

- `kpExceptionalResidueLocalFactorizationProperties_of_inputs`: for the cover
  `D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, a lift `σ` of the
  rational points, the character `ε` and an additive measure `μA` on `𝔸_K`, with `𝔸_K / K` compact,
  the properties `KPExceptionalGlobalKernelProperties`, `KPEisensteinContinuationProperties` and
  `KPExceptionalLongResidueLocalFactorizationProperties` imply
  `KPExceptionalResidueLocalFactorizationProperties`.
- `kpExceptionalResidueLocalFactorizationStatement_of_inputs`:
  `KPExceptionalGlobalKernelStatement`, `KPEisensteinContinuationStatement` and
  `KPExceptionalLongResidueLocalFactorizationStatement` imply
  `KPExceptionalResidueLocalFactorizationStatement`.

Two private lemmas shrink domains. A function meromorphic with domain of holomorphy `U` is
meromorphic with every smaller open dense domain (`IsMeromorphicOn`). A residue in the sense of
`IsKPExceptionalResidue` along `U` is also one along every smaller domain, since the limit is
taken through a smaller set.

## Proof

Fix the data of `KPExceptionalResidueLocalFactorizationProperties`: `ω`, `l`, `χ`, `Λ`, the
continued Eisenstein series `Eis` with domain `U`, its residue `θ`, and the local data `v`, `D_v`,
`P`, `g`, `μ` and `I`.

1. `KPEisensteinContinuationProperties` gives functions `Mw w ω` and a domain `U₀ ω`. In the
   dominant region, `I_w (F ν) g = borelHeightCharacter (fun i => ν (w⁻¹ i)) t * Mw w ω ν f g` for
   every permutation `w`. For `f ∈ 𝓕₀(ω)` and every `g`, `ν ↦ Mw w ω ν f g` is meromorphic with
   domain `U₀ ω`. Take `Iw = Mw w₀ ω` for `w₀ = Fin.revPerm`. Since `w₀⁻¹ i = Fin.rev i`, the
   identity in the dominant region is the one required of `Iw` by
   `KPExceptionalGlobalKernelProperties` and `KPExceptionalLongResidueLocalFactorizationProperties`.
2. `U` and `U₀ ω` are open and dense: they are the domains of the meromorphic functions
   `ν ↦ Eis ν 0 1` and `ν ↦ Mw w₀ ω ν 0 1`. So `U ∩ U₀ ω` is open and dense, and both `Eis` and `Iw`
   are meromorphic with domain `U ∩ U₀ ω`.
3. `KPExceptionalGlobalKernelProperties`, applied to `Eis`, `Iw` and `U ∩ U₀ ω`, gives a limit `Ĩ`
   of `Iw` at `0` normalized as the residues along `U ∩ U₀ ω`. For every residue of `Eis` along
   `U ∩ U₀ ω` it also gives `θ f = 0 ↔ Ĩ f = 0` on `𝓕₀(ω)`. The residue `θ` along `U` is one along
   `U ∩ U₀ ω`.
4. `KPExceptionalLongResidueLocalFactorizationProperties`, applied to `Iw`, `U ∩ U₀ ω`, `Ĩ` and
   the local data, bounds `𝓕₀(ω)` by the supremum of the ranges of the intertwining maps `T` with
   `I x = 0 → Ĩ (T x) = 0`. Each such `T` takes values in `𝓕₀(ω)`, so by step 3 it also satisfies
   `I x = 0 → θ (T x) = 0`. The supremum over the larger family of the target is therefore larger
   (`biSup_mono`), which gives the conclusion.

For the `Statement` form, take `μA = adeleCovolumeHaar K`. This is a Haar measure with
`meas(𝔸_K / K) = 1` (`isCovolumeOneAdeleHaar_adeleCovolumeHaar`). Compactness of `𝔸_K / K` is
`compactSpace_adeleQuotient`. Then specialize the three statements to the Hilbert-symbol cover and
its rational lift and apply the theorem above.

The two statements elaborate the field structure of the completion at `v` with different, but
definitionally equal, proof arguments. So the last steps of the proof unify the types of `I` and
of the maps `T` at reducible transparency, where the arguments are compared directly.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. The retained source is `kazhdan-patterson-1984-metaplectic-forms`,
  SHA-256 `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`. Subtract 33 from
  printed page numbers for the PDF pages. The normalized operator `Ĩ_{w₀}` and its factorization
  over the places are on p. 114. Theorem II.2.1 and its proof are on p. 118.
  [Published article](https://pmihes.centre-mersenne.org/articles/10.1007/BF02698770/)
