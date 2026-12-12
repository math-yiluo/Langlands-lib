# The weighted fibre identity from local matching at finitely many places

The module `Langlands.Shimura.Unitary.HarrisClozelFibreWeightAssembly` (namespace
`Langlands.Shimura.HarrisClozel`) derives the comparison of total fibre weights of the module
`HarrisClozelStableFibreClasses`, `divisionFibreTotalWeight_eq_unitaryContributingTotalWeight`,
from local stable matching at the places of one finite set `S`. That theorem takes as hypotheses
a norm-one fibre point `x₀`, a point `y'` of `G₀(𝔸_ℚ)` with image conjugate to `1 ⊗ a`, a finite
set `T ⊇ S` with integral fibre and tail conditions outside `T`, local stable matchings at the
places of `T`, families of global points built from local representatives, the closedness of the
twisted orbits on the fibre and compatible quotient measures. This module constructs all of
these data.

## Setting

`D : CentralSimpleUnitaryData E F A n` is the Harris division datum (`E` totally real, `F / E`
totally complex quadratic, `A` a central division algebra over `F` with the involution
`σ = D.involution` of the second kind), `G_d = divisionGroup`, `G_ℚ = divisionRationalGroup D`
with twist `θ_ℚ`, `G₀ = D.rationalUnitaryGroupScheme` (connected reductive, `hG₀`) with the
inclusion `j : G₀(𝔸_ℚ) → G_ℚ(𝔸_ℚ)` induced by `unitaryDivisionInclusion D`, `Γ₀` the principal
norm-one points of `G₀` and `e = divisionRationalAdelicEquiv D : G_d(𝔸_F) ≃ G_ℚ(𝔸_ℚ)`. The unit
`δ ∈ Aˣ` has regular twisted norm `a = D.involution.twistedNorm δ`
(`Fact (JacquetLanglands.IsRegular F A a)`). For the main theorem `A` is also finite dimensional
over `E`, and the archimedean charts `C : HarrisSignatureCharts D.toSecondKindInvolution n Φ`
enter only through the representatives of the local classes.

## Generic results

- `exists_finset_of_eventually_cofinite h`: a property holding at all but finitely many points
  holds outside a finite set.
- `exists_isCompatible_transportOrbitSubgroupMeasure h hH μG m0`: for an equality `h : H' = H`
  of subgroups with `H` closed in a locally compact group and regular right-invariant Haar
  measures `μG`, `m0`, some quotient measure is compatible with `μG` and the measure `m0` carried
  to `H'`.
- `exists_isCompatible_map_continuousMulEquiv hH e μG m0`: for an isomorphism of topological
  groups `e : K ≃ₜ* H` onto a closed subgroup and regular right-invariant Haar measures `μG` on
  the group and `m0` on `K`, some quotient measure is compatible with `μG` and the image of `m0`.
- `exists_isPlaceRepresentativeFamily T rep y₀`: for a finite set `T` of places, local points
  `rep v j` at the places `v ∈ T` and an adelic point `y₀`, there is a family `Y` of adelic points
  with components `rep v (t v)` at `v ∈ T` and those of `y₀` outside `T`
  (`IsPlaceRepresentativeFamily`).

## Principal points and the places of the comparison

- `map_rationalNormOne_eq_divisionRationalAdelicPoint D hG₀ p`: the image under `j` of a
  principal norm-one point `p` of `G₀` is the rational point `1 ⊗ g`, `g ∈ Aˣ` the coordinates of
  `p` (`rationalNormOneEquiv D p`).
- `eventually_fibreTail D hG₀ δ ha hp`: for `a` unitary (`ha`) and equal to the coordinates of
  `p` (`hp`), at all but finitely many primes `q` the integral fibre conditions
  (`IsPlaceIntegralFibre D a q`) hold, the component of `e(x₀)` for the principal point
  `x₀ = divisionRationalNormOne F A δ` lies in the good level `divisionGoodLevels D q` and
  satisfies the twisted coset condition, and the component of `p` lies in `unitaryGoodLevels D q`
  and satisfies the coset condition.
- `fibreTailPlaces D hG₀ δ ha hp S` (definition): the finite set of places consisting of `S`, the
  infinite place and the primes outside a finite set chosen by `eventually_fibreTail`.
- `subset_fibreTailPlaces`, `inl_mem_fibreTailPlaces`: it contains `S` and the infinite place.
- `fibreTail_of_not_mem`: at every prime outside it, the conditions of `eventually_fibreTail`
  hold.

## Main result

`divisionFibreTotalWeight_eq_unitaryContributingTotalWeight_of_places`: let `δ ∈ Aˣ` have
regular unitary twisted norm `a` equal to the coordinates of a principal point `p` of `G₀`,
`μF` a regular right-invariant Haar measure on the common fibre centralizer `C_δ`, `νF` a
quotient measure compatible with Haar measure on `N_d` and `μF`, `φ ∈ C_c(G_d(𝔸_F))` and
`f : G₀(𝔸_ℚ) → ℂ`. Let `S` be a finite set of places of `ℚ` containing the infinite place
(`hS`) and every prime that is not good for `D` (`hSgood`, `IsDivisionGoodPlace`), and `NE`,
`NF` local Haar measures on `G_ℚ` and `G₀` giving the good levels volume one outside `S`
(`AdelicHaarFactors`). Suppose `φ ∘ e⁻¹` and `f` are restricted tensor products over `S` of local
functions `φS v` and `fS v` (`IsAdelicFactorization`), and that at every `v ∈ S` these match
stably on the local fibre of `1 ⊗ a` (`IsPlaceStableFibreMatching`) for every local fibre point,
every system of representatives of the local twisted classes and of the local stable classes, and
every choice of conjugators. Then

`c_F · W_div = 2^r · c · (c_E · W_unit)`,

where `W_div = divisionFibreTotalWeight D δ νF` of the canonical norm-one average of `φ`,
`W_unit` the total contributing Gram-class weight of the canonical norm-one average of `f` for
the principal centralizer measure built from `μF`, `c_E`, `c_F` the scalars of `NE`, `NF`, `r`
the positive centre rank `divisionPositiveCentreRank F A` and `c = divisionRationalHaarScalar D`.

## Proofs

- `exists_isCompatible_transportOrbitSubgroupMeasure`: after substituting the equality, the
  Library's `compatibleMeasureExists`. `exists_isCompatible_map_continuousMulEquiv`: the image
  measure is a regular right-invariant Haar measure (`isHaarMeasure_map`, `Regular.map`,
  `isMulRightInvariant_map`), then `compatibleMeasureExists`.
- `exists_isPlaceRepresentativeFamily`: glue (`glue`, `atPlace_glue`) the local family equal to
  `rep v (t v)` on `T` and to the components of `y₀` elsewhere; it agrees with `y₀` at almost all
  places (`isAdelicFamily_of_eventually_eq`).
- `map_rationalNormOne_eq_divisionRationalAdelicPoint`: compare rational coordinates
  (`divisionRationalAdelicUnits_rcoord_map`, `divisionRationalAdelicUnits_rcoord_adelicPoint`,
  `unitaryNormOneEquiv_rational`).
- `eventually_fibreTail`: combine `eventually_isPlaceIntegralFibre`,
  `eventually_isTwistedCosetCondition_divisionGoodLevels` (with
  `rationalInvolution_twistedNorm`), `eventually_atPlace_mem_unitaryGoodLevels` and
  `eventually_isTwistedCosetCondition_unitaryGoodLevels`; the principal point `x₀` maps to
  `1 ⊗ δ` (`divisionRationalAdelicEquiv_divisionRationalNormOne`), and the component of `p` maps
  to the conjugate `1⁻¹ (1 ⊗ a) 1` of `1 ⊗ a`.
- Main result: take `x₀ = divisionRationalNormOne F A δ` (its coordinates are `1 ⊗ δ`,
  `coord_divisionRationalNormOne`), `y' = p` with conjugator `g = 1`,
  `T = fibreTailPlaces D hG₀ δ ha hp S`, representatives from
  `nonempty_placeFibreRepresentatives` and `nonempty_placeStableRepresentatives` (module
  `HarrisClozelPlaceRepresentatives`) with chosen conjugators, and local functions equal to
  `φS v`, `fS v` on `S` and to the characteristic functions of the good levels on `T \ S`, so that
  the factorizations extend to `T` (`IsAdelicFactorization.of_subset`). The local matching holds
  on `S` by hypothesis and on `T \ S`, a set of good primes, by
  `isPlaceStableFibreMatching_indicator_goodLevels` (module `HarrisClozelGoodPlaceStableMatching`)
  with the volume conditions of `NE`, `NF`. The closedness of the twisted orbits on the fibre is
  `isClosed_divisionTwistedOrbit_of_fibre` (module `HarrisClozelFibreClosedOrbits`). The families
  `Y`, `Y'` and the conjugators `gY` come from `exists_isPlaceRepresentativeFamily`; their fibre
  and conjugacy conditions are checked place by place (`ext_atPlace`, `atPlace_map`,
  `atPlace_divisionRationalAdelicTwist`). The quotient measures come from the two generic
  existence results, applied to `twistedCentralizer_divisionRationalAdelicTwist_eq` and to
  `adelicFibreCentralizerEquiv`. Then apply
  `divisionFibreTotalWeight_eq_unitaryContributingTotalWeight`.

## Origin

Clozel (1991, Section 4.3, printed p. 122 onwards) compares the regular elliptic terms of the
twisted trace formula for the division algebra with those of the trace formula for the unitary
group; at the places outside a finite set the test functions are the characteristic functions of
maximal compact subgroups, and the comparison reduces to the association of the test functions
at the remaining places ((4.15)(i), Section 4.4, printed p. 125). This module carries out this
reduction for the Library's comparison of total fibre weights; the construction of the auxiliary
data (tail places, representative families, quotient measures) is internal.
