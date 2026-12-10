# Norm-one and full orbital integrals on the unitary group of the Harris division datum

The module `Langlands.Shimura.Unitary.HarrisClozelUnitaryNormOneFull` compares two kinds of
orbital integrals on the unitary group `G₀` of a Harris division datum. The first kind lives on
the norm-one subgroup `N₀ ⊆ G₀(𝔸_ℚ)` and integrates the canonical norm-one average of a test
function. The second kind lives on `G₀(𝔸_ℚ)` and integrates the test function itself. The
module shows that they are equal, with no constant.

## Setting

- `D : CentralSimpleUnitaryData E F A n` is a CM datum: `E` is totally real, `F/E` is a totally
  complex quadratic extension, and `A` is an `F`-algebra (a ring) with compatible `ℚ`-algebra
  structures.
- `hdiv : D.IsDivision` and `hG₀ : IsConnectedReductive G₀`, where
  `G₀ = D.rationalUnitaryGroupScheme` is the unitary group over `ℚ`.
- `H₀ = G₀(𝔸_ℚ)` and `N₀ = normOneSubgroup ℚ G₀`. Both carry their Library Haar measure `haar`.
- `A₀` is the group of positive real points of the canonical central split torus of `G₀`.
  The measure `intrinsicPositiveHaarMeasure` on `A₀` is the one used by
  `canonicalNormOneAverage`.
- For a point `x`, the centralizer of `x` is the twisted centralizer for the identity twist.
  Coset spaces carry the Borel σ-algebra of the quotient topology.

## Definitions

- `unitaryNormOneHomeo D hdiv hG₀ : N₀ ≃ H₀` is the inclusion of `N₀`, as an isomorphism of
  topological groups. It is surjective because every adelic point of `G₀` has norm one
  (`rationalUnitaryNormOneSubgroup_eq_top`).
- `unitaryPositiveCentreMass D hG₀ : ℝ≥0` is the total mass `m` of `intrinsicPositiveHaarMeasure`
  on `A₀`, converted to a real number.

## Results

- `unitaryNormOneHomeo_apply`: the equivalence sends `x` to `x` viewed in `H₀`.
- `unitaryPositivePointMap_eq_one`: every point of `A₀` maps to `1` in `H₀`.
- `unitaryPositiveCentre_subsingleton`: `A₀` has at most one point.
- `unitaryPositiveCentreMass_spec`: the measure of `A₀` is `m`, and `0 < m`.
- `canonicalNormOneAverage_unitary`: for `f : H₀ → ℂ` and `x ∈ N₀`, the canonical norm-one
  average of `f` at `x` is `m · f(x)`.
- `haar_eq_smul_map_unitaryNormOneHomeo`: Haar measure on `H₀` is `m` times the image of Haar
  measure on `N₀` under `unitaryNormOneHomeo`.
- `unitaryNormOneHomeo_twist`: the equivalence intertwines the identity twists. This is the
  input needed by the Library's `twistedCentralizerEquiv`.
- `twistedOrbitalIntegral_unitaryNormOneAverage`. Hypotheses:
  - `x ∈ N₀`;
  - `μC` is a right invariant measure on the centralizer of `x` in `N₀`;
  - `ν` is a quotient measure compatible with `haar` on `N₀` and `μC`;
  - `M` is a measure on the centralizer of `x` in `H₀` that is right invariant, finite on
    compacts and positive on open sets;
  - `hM`: `M` is the image of `μC` under `twistedCentralizerEquiv`;
  - `ν'` is a quotient measure compatible with `haar` on `H₀` and `M`.

  Then for every `f : H₀ → ℂ`, the orbital integral at `x` in `N₀`, for `ν`, of the canonical
  norm-one average of `f` equals the orbital integral at `x` in `H₀`, for `ν'`, of `f`.

No integrability hypothesis is needed. Each orbital integral is a Bochner integral, and the
identities hold for these integrals in general.

## Proofs

- Triviality of `A₀`. The Library's `positiveCentreEquiv` identifies `A₀` with the canonical
  subgroup of `H₀`. This subgroup is trivial (`rationalUnitaryCanonicalSubgroup_eq_bot`). So every
  point of `A₀` maps to `1`, and `A₀` has at most one point.
- The mass. `A₀` is finite, hence compact. So the Haar measure `intrinsicPositiveHaarMeasure`
  gives it finite and positive mass.
- The average. The integrand `a ↦ f(a x)` of `canonicalNormOneAverage` is the constant `f(x)`.
  Its integral is `m · f(x)`.
- Haar measures. The Library's `measurePreserving_normOneDecomposition_intrinsic` shows that
  multiplication `A₀ × N₀ → H₀` carries the product of `intrinsicPositiveHaarMeasure` and Haar
  measure on `N₀` to Haar measure on `H₀`. Since `A₀` maps to `1`, multiplication is the second
  projection followed by the inclusion. The second projection carries the product measure to
  `m` times Haar measure on `N₀`.
- Orbital integrals. The Library's `isCompatible_map_twistedOrbit` shows that the image of `ν` is
  compatible with the image of `haar` on `N₀` and with `M`. The twisted centralizer in `H₀` is
  closed. So the Library's scaling theorem `IsCompatible.smul_eq_smul` gives `ν' = m · (image of
  ν)`. The Library's `integrable_and_twistedOrbitalIntegral_map_equiv` identifies the orbital
  integral of `f` for the image of `ν` with the orbital integral of `f ∘ unitaryNormOneHomeo`
  for `ν`. Hence the orbital integral of `f` for `ν'` is `m` times the orbital integral of
  `f ∘ unitaryNormOneHomeo` for `ν`. By the formula for the average, this is the orbital
  integral of the canonical norm-one average of `f` for `ν`.

## Scope

- The value of `m` is not computed. The result does not depend on it.
- The centralizer measure on `H₀` must be exactly the image of `μC`.

## Origin

In Clozel 1991, (4.4)–(4.5) (printed p. 122), the stabilized trace formula of the unitary group
`U` is written with stable orbital integrals `SO_γ(f)` of a function `f` on `U(𝔸)`. Each
`SO_γ(f)` is a sum of orbital integrals `O_δ(f)` at points `δ ∈ U(𝔸)`. In §4.4 (printed p. 125)
this formula is compared with the twisted formula (4.13). The Library's trace expansion for `G₀`
(`rationalUnitaryCanonicalTraceExpansion`) is instead written with orbital integrals on the
norm-one subgroup of the canonical norm-one average of `f`. This module derives that, for the
Harris unitary group, the two orbital integrals agree. It uses the Library's triviality of the
canonical subgroup of `G₀`, its normalization of the positive Haar measure, and the Library's
change of variables `twistedOrbitalEquiv`. It adds no further mathematical input.
