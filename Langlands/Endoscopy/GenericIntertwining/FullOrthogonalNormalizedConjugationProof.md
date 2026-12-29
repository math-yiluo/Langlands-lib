# Conjugation of Arthur's normalized operators for `O_{2m+2}`

The module `Langlands.Endoscopy.GenericIntertwining.FullOrthogonalNormalizedConjugationProof`
proves `FullOrthogonalNormalizedConjugationStatement`, stated in the module
`FullOrthogonalNormalizedConjugationStatement`, as the theorem
`Langlands.Endoscopy.GenericIntertwining.fullOrthogonalNormalizedConjugation`.

## Statement

For the full orthogonal group `G = ClassicalTits.Even.fullPoints m d` (`O_{2m+2}`) over a
p-adic field, let `x` be a Weyl lift whose representative `x̃` reads in the split coordinates
of a square root `ρ` of `d` as the Tits matrix of a signed permutation `a`. Write `M` and `M'`
for the source and target Levi subgroups, with `S = P(M)` and `S' = P(M')`. The meromorphic
families `J` for `π_z` and `J'` for `x π_z` realize the same-Levi integrals for
`fullOrthogonalArthurMeasure` on a nonempty open set for each indicated pair. The normalizing
factors `r` and `r'` use the original and transported weight data, respectively.

For every `z₀`, let `R` and `R'` be the values given by `SameLeviFamily.normalizedValue`
for `z ↦ r(z)⁻¹ • J(z)` on `S` and `z ↦ r'(z)⁻¹ • J'(z)` on `S'`. Under the hypotheses
in the statement's docstring, the theorem proves `SameLeviFamily.Conjugates x R R'`.

On the source side, `SameLeviFamily.IsNormalizedValue` asks for a family holomorphic at
`z₀` in the compact picture of `K` that agrees with the normalized product on `S × S`
for all `z` in a dense open subset of a neighborhood of `z₀`. The construction takes the
value at `z₀` of such a continuation on `S × S` and extends it by zero off `S × S`.
If no such value exists, it returns the zero family. The target uses the same convention
with `S' × S'`. The dense open set may omit `z₀`, so evaluating the two factors separately
there need not give the continued value.

## Proof

`fullOrthogonalNormalizedConjugation_of_measureTransport` derives the statement from
`FullOrthogonalArthurMeasureTransportStatement`.
`fullOrthogonalNormalizedConjugation` applies it to `fullOrthogonalArthurMeasureTransport`
(module `FullOrthogonalArthurMeasureTransportProof`).

The derivation applies the generic comparison
`SameLeviFamily.conjugates_normalizedValue_of_realizesOn` (module `ConjugateComparison`) and
checks its hypotheses for `O_{2m+2}`:

- **Finiteness of `P(M')`:** `parabolicsWithLevi_fullParabolic_finite` (module
  `FullOrthogonalLeviFinite`).
- **The block valuation is trivial on Levi components of `Q.P ∩ K`** for `Q ∈ P(M)`:
  `parabolicsWithLevi_valuation_projection_eq_one` (module `ProjectionValuationCompact`).
  Its inputs are the continuity of `fullOrthogonalBlockValuation`
  (`BlockValuation.continuous_ofComap`, using that the kernel of the normalized valuation on
  units is open), the closedness of the standard parabolics
  (`ClassicalTits.Even.isClosed_fullP`), the continuity of their Levi projections
  (`ClassicalTits.Even.continuous_fullParabolic_projection`, module
  `TitsEvenFullParabolicTopology`), and the compactness of `K`.
- **Smoothness of `x π`:** `x π` is `π` composed with the continuous isomorphism `x.levi⁻¹`,
  so the preimage of an open stabilizer is open.
- **Cofinality of compact open subgroups in `M'`** follows by applying
  `Langlands.Plancherel.StandardIntertwining.compactCofinal` from `StandardIntertwiningIntegral`
  to the closed subgroup `M'` (`ClassicalTits.Even.isClosed_fullM` from `EvenFullLevi`).
- **Transport of `P(M)` onto `P(M')`:** `x.push`, `x.pull` and
  `Lift.Transports.mem_parabolicsWithLevi_iff`.
- **Transport of Arthur's measures:** the hypothesis
  `FullOrthogonalArthurMeasureTransportStatement`.
- **Equality of normalizing factors on transported pairs:**
  `normalizingFactor_frameWeightData_transport` (module `NormalizingFactorTransport`). It uses
  that the frame `fullFrame m d ρ hρ` is faithful, which is the first part of
  `ClassicalTits.Even.fullGeometry : FullGeometryStatement` (module
  `TitsEvenFullGeometryProof`).

The measurable structure on each quotient `(N_Q ∩ N_{Q'}) \ N_{Q'}` is the Borel σ-algebra,
as in the statement.
