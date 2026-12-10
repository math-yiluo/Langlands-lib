# The unitary spectral transform on `[G]`

`Langlands.Global.relativeSpectralTransform` proves
`Langlands.Global.RelativeSpectralTransformStatement` (module
`Langlands.Global.AdelicRelativeSpectralTransformStatement`): Getz–Hahn 2024, §10.5,
(10.22)–(10.24) and Theorem 10.5.1, which is Arthur 2005, Theorem 7.2(b), on
`[G] = A_G G(F) \ G(𝔸)`.

Let `(P i)_{i ∈ I}` be a finite family of pairwise associate standard parabolics `P i = M i U i`
above a minimal parabolic, with all the data of the statement: coordinates `eG` of `𝔞_G^*` in
which the Haar measure of `A_G` is `κ` times Lebesgue measure (`IsSplitCentreChart hG eG κ`),
coordinates `er i` of `(𝔞_{M i}^G)^*` and `e i` of `𝔞_{P i}^*` adapted to `eG`
(`IsRelativeParameterChart`), measure-preserving coordinate forms `τ i i' t` of the Weyl maps,
`n_i = ∑ i', |Ω(P i, P i')|` and imaginary intertwining operators `Mop`. Then there is a linear
isometry `Ē` from the Weyl-compatible families on the relative parameters
(`relativeSymmetricFamilySpace`) into `L²([G])` such that

1. the smooth compactly supported families (`IsRelativeSmoothCompactFamily`) span a dense
   subspace;
2. `Ē` sends a smooth compactly supported family with `F_i(λ) = ∑ j, c i j(λ) • v i j` to the
   class of `y ↦ ∑ i, n_i⁻¹ ∫ ∑ j, c i j(λ) E_{ij}(i er_i(λ))(y) dλ`, `dλ = κ • spectralMeasure`,
   for all Eisenstein continuations `E_{ij}` of the `v i j`: functions meromorphic on the whole
   complex parameter space whose domain of holomorphy `D i` contains the imaginary axis
   `i(X^*(P i) ⊗ ℝ)` (`IsMeromorphicInCoordinatesOn (fun λ => E_{ij}(λ)(g)) (D i)` for every
   `g`), and which agree with the Eisenstein series `E(v i j, λ)` for all sufficiently regular
   parameters `λ`;
3. the range of `Ē` is `parabolicSpectrum` of each `P i`.

## Proof

The transform of a smooth compactly supported family is
`relativeTransformSum er nP κ c E`, the function
`g ↦ ∑ i, n_i⁻¹ ∫ ∑ j, c i j(λ) E_{ij}(i er_i(λ))(g) dλ` on `G(𝔸)`
(module `AdelicRelativeSpectralTransformSum`).

### Continuations

Every finite family of square-integrable inducing forms of `P i` has Eisenstein continuations
in the sense above: meromorphic on the whole parameter space, holomorphic on an open domain
`D i` containing the imaginary axis (the domain of holomorphy in
`IsMeromorphicInCoordinatesOn`), and equal to the Eisenstein series for sufficiently regular
parameters. This is
`EisensteinImaginaryContinuationStatement`, the middle component of
`eisensteinTruncationImaginaryInputs_of_uniformAsymptotics
localTruncatedEisensteinFamilyUniformAsymptotics`. The proof uses it for all `i` at once
(`hcont`).

### The isometry

`exists_linearIsometry_of_wavePackets_submodule` (module `AdelicSpectralTransformReduction`)
extends a Gram-preserving correspondence from a dense set to a linear isometry. It is applied
with

- `V = relativeSymmetricFamilySpace`, complete by `completeSpace_relativeSymmetricFamilySpace`;
- the set of smooth compactly supported families, whose span is dense by
  `relativeSmoothCompactFamily_dense`;
- the relation `Rel Φ f`: `Φ` is a smooth compactly supported family with coefficients `c`
  and generators `v`, `E` is an Eisenstein continuation of the `v`, and
  `f = relativeTransformSum er nP κ c E ∘ out` on `[G]`;
- existence of a related `f` from the continuations above;
- the Gram identity `relativeTransformSum_gram`: each `f` is square integrable and
  `∫_{[G]} conj f₁ · f₂ = ⟪Φ₁, Φ₂⟫`;
- no translations (index type `Empty`).

It returns `Ē` with `Ē Φ = f` almost everywhere whenever `Rel Φ f`, which gives clause 2
directly, and with closed range.

### The range

`range_eq_parabolicSpectrum_of_core` (module `AdelicRelativeSpectralTransformRange`) computes
the range of such an isometry from two inputs.

- Every single-generator wave packet `y ↦ ∫ c(λ) E(i er_i(λ))(y) dλ` of `P i` (smooth
  compactly supported `c`, a square-integrable inducing form `v`, a continuation `E` of `v`) is
  `Ē x` for some `x`. By `exists_relativeSymmetrizedWavePacket` it is the transform of a smooth
  compactly supported Weyl-compatible family, the symmetrization of `c • [v]`. Then `Rel`
  applies.
- For each smooth compactly supported family `x`, `Ē x` is a finite sum of such wave packets:
  `relativeTransformSum_eq_sum` writes the transform as a sum over `i` and `j` of
  single-generator packets with coefficients `n_i⁻¹ κ c i j`.

The pairwise association of the `P i` comes from the nonempty Weyl sets
(`hne` with `hwc`).
