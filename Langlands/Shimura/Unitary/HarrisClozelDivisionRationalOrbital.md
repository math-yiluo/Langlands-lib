# Twisted orbital integrals of the Harris division group over `ℚ`

The module `Langlands.Shimura.Unitary.HarrisClozelDivisionRationalOrbital` moves twisted orbital
integrals on the adelic Harris division group `G_d(𝔸_F)` to the group `G_ℚ(𝔸_ℚ)` of the same
algebra viewed over `ℚ`. The change of variables is the isomorphism
`e = divisionRationalAdelicEquiv D`. The only new ingredient is the constant comparing the two
fixed Haar measures.

## Setting

- `D : CentralSimpleUnitaryData E F A n` is a CM datum: `E` is totally real, `F/E` is a
  totally complex quadratic extension, and `A` is a finite-dimensional `F`-algebra (a ring
  here; no division hypothesis is needed). `A` also carries compatible `ℚ`-algebra structures.
- `G_d = divisionGroup` is the unit group of `A` over `F`, with adelic points `G_d(𝔸_F)`. Its
  twist `θ` is `divisionAdelicInvolution D`, as a monoid homomorphism.
- `G_ℚ = divisionRationalGroup D` is the unit group of `A` as a `ℚ`-algebra, with adelic points
  `G_ℚ(𝔸_ℚ)` and twist `θ_ℚ = divisionRationalAdelicTwist D`.
- `e = divisionRationalAdelicEquiv D : G_d(𝔸_F) ≃ G_ℚ(𝔸_ℚ)` is an isomorphism of topological
  groups. Both groups carry their Library Haar measure `haar` and Borel σ-algebras. Coset spaces
  carry the Borel σ-algebra of the quotient topology.
- For a point `x`, `C_x` is the twisted centralizer `{c | c⁻¹ x θ(c) = x}`. The map
  `twistedCentralizerEquiv e θ θ_ℚ _ x : C_x ≃ C_{e x}` is the restriction of `e`, and
  `twistedOrbitQuotientEquiv e θ θ_ℚ _ x : C_x \ G_d(𝔸_F) ≃ C_{e x} \ G_ℚ(𝔸_ℚ)` is the map induced
  by `e` on coset spaces. Both are Library constructions.

## Definition

`divisionRationalHaarScalar D : ℝ≥0` is the Haar scalar factor
`haarScalarFactor (e_* haar) haar` of the image of Haar measure on `G_d(𝔸_F)` with respect to
Haar measure on `G_ℚ(𝔸_ℚ)`. It is the constant `c` with `e_* haar = c · haar`.

## Results

- `map_haar_divisionRationalAdelicEquiv`: `e_* haar = c · haar` with
  `c = divisionRationalHaarScalar D`.
- `divisionRationalHaarScalar_pos`: `0 < c`.
- `divisionRationalAdelicEquiv_involution x`: `e (θ x) = θ_ℚ (e x)`. This restates
  `divisionRationalAdelicEquiv_involution` with `θ` as a monoid homomorphism.

The next three results share these hypotheses:

- `x ∈ G_d(𝔸_F)`;
- `μC` is a right invariant measure on `C_x`;
- `ν` is a measure on `C_x \ G_d(𝔸_F)`, compatible with `haar` and `μC` (`IsCompatible`);
- `M` is a measure on `C_{e x}` that is right invariant, finite on compacts and positive on open
  sets;
- `hM`: the image of `μC` under `twistedCentralizerEquiv` is `M`;
- `ν'` is a measure on `C_{e x} \ G_ℚ(𝔸_ℚ)`, compatible with `haar` and `M`.

Under these hypotheses:

- `eq_smul_map_twistedOrbitQuotientEquiv`: `ν' = c⁻¹ · (twistedOrbitQuotientEquiv …)_* ν`.
- `integrable_divisionRationalAdelicEquiv_iff`: for every `f : G_ℚ(𝔸_ℚ) → ℂ`, the twisted orbit
  function of `f` at `e x` is integrable for `ν'` if and only if the twisted orbit function of
  `f ∘ e` at `x` is integrable for `ν`.
- `twistedOrbitalIntegral_divisionRationalAdelicEquiv`: for every `f : G_ℚ(𝔸_ℚ) → ℂ`,
  `c · TO_{θ_ℚ}(e x, ν', f) = TO_θ(x, ν, f ∘ e)`.
- `twistedOrbitalIntegral_eq_divisionRationalAdelicEquiv`: for every `φ : G_d(𝔸_F) → ℂ`,
  `TO_θ(x, ν, φ) = c · TO_{θ_ℚ}(e x, ν', φ ∘ e⁻¹)`.

No integrability hypothesis is needed for the two equalities. Each orbital integral is a
Bochner integral, and the change of variables holds for these integrals in general.

## Proofs

- Haar measure. The image of a Haar measure under an isomorphism of topological groups is a
  Haar measure (Mathlib's `ContinuousMulEquiv.isHaarMeasure_map`). The group `G_ℚ(𝔸_ℚ)` is
  locally compact and second countable. So Mathlib's uniqueness theorem
  `isMulLeftInvariant_eq_smul` gives `e_* haar = c · haar`, and
  `haarScalarFactor_pos_of_isHaarMeasure` gives `c > 0`.
- Quotient measures. The Library's `isCompatible_map_twistedOrbit` shows that the image of `ν`
  is compatible with `e_* haar` and the image of `μC`, which is `M` by `hM`. Now
  `haar = c⁻¹ · e_* haar`. The twisted centralizer `C_{e x}` is closed, since `θ_ℚ` is
  continuous (`continuous_divisionRationalAdelicTwist`). So the Library's scaling theorem
  `IsCompatible.smul_eq_smul`, with ambient factor `c⁻¹` and centralizer factor `1`, gives
  `ν' = c⁻¹ · (image of ν)`.
- Orbital integrals. The Library's `integrable_and_twistedOrbitalIntegral_map_equiv` identifies
  integrability and orbital integrals for the image of `ν` with those for `ν`. Scaling the
  measure by `c⁻¹ ≠ 0` preserves integrability in both directions and multiplies the integral by
  `c⁻¹` (`integral_smul_nnreal_measure`). For a function `φ` on `G_d(𝔸_F)`, apply the result to
  `f = φ ∘ e⁻¹`, so that `f ∘ e = φ`.

## Scope

- The constant `c` is not computed. It depends on the normalizations of the two Haar measures.
- The centralizer measure on `G_ℚ(𝔸_ℚ)` must be exactly the image of `μC`. A multiple of the
  image can be handled by rescaling `ν'`.

## Origin

In Clozel's Lemma 4.5 (Clozel 1991, §4.3, (4.10), printed p. 124), the left side is a sum,
weighted by `⟨obs(η), κ⟩`, of twisted orbital integrals `O_{ηθ}(φ)` at points `η` of the adelic
points of the base change group. Clozel works over the totally real field. In the Library, the Harris
division datum has two models of these adelic points. The trace comparison
(`HarrisClozelTraceComparison`) is stated on `G_d(𝔸_F)`. The place-by-place good levels and twists
(`divisionGoodLevels`, `divisionRationalLocalTwist`) are stated on `G_ℚ(𝔸_ℚ)`, over the places of
`ℚ`. This module derives the passage between the two models from the Library's change of
variables `twistedOrbitalEquiv` for an intertwining isomorphism of topological groups, and from
the uniqueness of Haar measure. It adds no mathematical input beyond these.
