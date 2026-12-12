# Rescaling the unitary test in the weighted fibre identity

The module `Langlands.Shimura.Unitary.HarrisClozelTotalWeightScaling` (namespace
`Langlands.Shimura.HarrisClozel`) shows that the total contributing Gram-class weight
`unitaryContributingTotalWeight` (module `HarrisClozelGeometricComparison`) is homogeneous in the
test function, and rewrites the weighted fibre identity
`divisionFibreTotalWeight_eq_unitaryContributingTotalWeight_of_places` (module
`HarrisClozelFibreWeightAssembly`) as an equality of total weights, with the constant moved into
the unitary test.

## Setting

As in `HarrisClozelFibreWeightAssembly`: `D` the Harris division datum, `G_ℚ` the unit group of
`A` over `ℚ`, `G₀` its unitary group (connected reductive, `hG₀`), `N₀` the norm-one adelic
points of `G₀`, `Γ₀` its principal points, and `δ ∈ Aˣ` with regular twisted norm `a`.

## Results

- `isUnitaryContributing_const_mul_iff D hG₀ hc f u`: for `c ≠ 0`, the predicate
  `IsUnitaryContributing` (module `HarrisClozelUnitaryTraceClasses`) holds for the test
  `x ↦ c · f x` at `u` exactly when it holds for `f`.
- `fibreWeightConstant D NE NF` (definition): for local Haar measures `NE`, `NF` on `G_ℚ` and `G₀`
  giving the good levels volume one outside `S` (`AdelicHaarFactors`), the complex number
  `2^r · c · c_E / c_F`, with `r = divisionPositiveCentreRank F A`,
  `c = divisionRationalHaarScalar D` and `c_E`, `c_F` the scalars of `NE`, `NF`.
- `fibreWeightConstant_ne_zero D NE NF`: this constant is nonzero.
- `contributingGramClasses_const_mul D hG₀ δ ha hc f`: for `c ≠ 0` and unitary `a`, the
  contributing Gram classes (module `HarrisClozelUnitaryRationalGramWeights`) of `x ↦ c · f x`
  are those of `f`.
- `unitaryAdelicOrbitalIntegral_const_mul` and `unitaryGramClassWeight_const_mul`: the adelic
  orbital integral and the Gram-class weight (module `HarrisClozelUnitaryGramClassWeights`) of
  `x ↦ c · f x` are `c` times those of `f`, for every `c`.
- `unitaryContributingTotalWeight_const_mul D hG₀ δ hp μC hc f`: for `c ≠ 0`, the total
  contributing Gram-class weight of `x ↦ c · f x` is `c` times that of `f`.
- `divisionFibreTotalWeight_eq_unitaryContributingTotalWeight_const_mul`: under the hypotheses
  of `divisionFibreTotalWeight_eq_unitaryContributingTotalWeight_of_places` (regular unitary
  twisted norm `a` equal to the coordinates of a principal point `p`, a finite set `S` of places
  containing the infinite place and the primes that are not good for `D`, factorizations of
  `φ ∘ e⁻¹` and `f` over `S`, and stable matching of the local functions at the places of `S`
  for every choice of representatives), the total class weight
  `divisionFibreTotalWeight D δ νF` of the canonical norm-one average of `φ` equals the total
  contributing Gram-class weight, for the principal centralizer measure built from `μF`, of the
  canonical norm-one average of `x ↦ fibreWeightConstant D NE NF · f x`.

## Proofs

- Contribution: `c · f(x) ≠ 0 ↔ f(x) ≠ 0` for `c ≠ 0`; the contributing Gram classes are
  defined through this predicate.
- The orbital integral and the Gram-class weight are defined by cases on conditions that do not
  involve the test; in the defined case the twisted orbital integral is linear
  (`Langlands.BaseChange.twistedOrbitalIntegral_const_smul`), otherwise both sides are `0`.
- Total weight: the index set is unchanged and `c · ∑ᶠ = ∑ᶠ c ·` (`mul_finsum_mem`).
- `fibreWeightConstant_ne_zero`: `divisionRationalHaarScalar_pos` and
  `AdelicHaarFactors.scalar_pos`.
- Final result: the weighted fibre identity gives `c_F · W_div = 2^r · c · (c_E · W_unit)`; the
  canonical norm-one average of `c · f` is `c` times that of `f`
  (`canonicalNormOneAverage_const_mul`), and the homogeneity of the total weight with
  `c = fibreWeightConstant D NE NF` and `c_F ≠ 0` gives the equality.

## Origin

Clozel (1991, Lemma 4.6, Section 4.4, printed p. 126) compares the twisted trace formula for the
division algebra with the trace formula for the unitary group for associated test functions,
where the association (4.15) (printed p. 125) involves the normalization of the local measures.
This module records the normalization constant of the Library's weighted fibre identity and moves
it into the unitary test; the homogeneity statements are elementary and the derivation is
internal.
