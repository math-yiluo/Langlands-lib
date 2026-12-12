# Closed twisted orbits on a regular twisted norm fibre

The module `Langlands.Shimura.Unitary.HarrisClozelFibreClosedOrbits` (namespace
`Langlands.Shimura.HarrisClozel`) proves that, for the Harris division datum `D` and a unit `δ`
of `A` whose twisted norm `a = δ σ(δ)⁻¹` is regular and unitary, every point of the adelic
twisted norm fibre of `δ` has a closed twisted orbit, provided the twisted classes of each local
fibre have a finite system of representatives. This is the closedness hypothesis `hcl` of
`divisionFibreTotalWeight_eq_unitaryContributingTotalWeight` (module
`HarrisClozelStableFibreClasses`); the representatives exist by
`nonempty_placeFibreRepresentatives` (module `HarrisClozelPlaceRepresentatives`).

## Setting

`D : CentralSimpleUnitaryData E F A n` is the Harris division datum: `E` totally real, `F / E`
a totally complex quadratic extension, `A` a central division algebra over `F`, finite
dimensional over `F`, with the involution `σ = D.involution` of the second kind.
`G_d = divisionGroup` is the unit group scheme of `A` over `F`, `G_ℚ = divisionRationalGroup D`
the unit group scheme of `A` over `ℚ`, `θ_ℚ = divisionRationalAdelicTwist D` the twist of
`G_ℚ(𝔸_ℚ)` and `divisionRationalLocalTwist D v` the twist of `G_ℚ(ℚ_v)` at a place `v` of `ℚ`.
`divisionRationalAdelicEquiv D : G_d(𝔸_F) ≃ₜ* G_ℚ(𝔸_ℚ)` is the comparison of adelic points.
`placeTwistedFibre D a v` is the local fibre `{y ∈ G_ℚ(ℚ_v) | y θ_v(y) = 1 ⊗ a}` (module
`HarrisClozelPlaceStableFibreMatching`). The twisted orbit of `y` is
`Set.range fun g => twistedConj θ g y`. On `ℚ_v ⊗_ℚ A` the module uses the module topology over
`ℚ_v`.

## Generic results

- `range_twistedConj_eq_of_isTwistedConjugate h`: twisted conjugate points have the same twisted
  orbit.
- `isClosed_range_twistedConj_of_subset_closure r hRX hXR hR hy`: let `X` be a subset of a
  topological group with a finite system `r : ConjugacyRepresentatives θ X` of twisted class
  representatives, and `R ⊆ X` with `X ⊆ closure R` such that every point of `R` has a closed
  twisted orbit. Then every point `y ∈ X` has a closed twisted orbit.

## Density of rational points

Here `k` is a field, `P` a nontrivial commutative topological ring and a `k`-algebra, `B` a
division ring finite dimensional over `k`, and `P ⊗_k B` carries the module topology over `P`.

- `span_tmul_subset_closure hk V`: if `k` is dense in `P` (`DenseRange (algebraMap k P)`), the
  `P`-span of the points `1 ⊗ w`, `w` in a `k`-subspace `V` of `B`, lies in the closure of these
  points.
- `twistLinear_baseChangeUnit σ δ`: for an involution `σ` of `B`, the map
  `x ↦ (1 ⊗ δ) σ_P(x) (1 ⊗ δ)⁻¹` of the extended involution `σ_P` is the scalar extension of
  `x ↦ δ σ(x) δ⁻¹`.
- `mem_closure_baseChangeUnit_fibre hk hval σ δ hy`: if `k` is dense in `P` and the units of
  `P ⊗_k B` form an open subspace (`hval`), every unit `y` of `P ⊗_k B` with
  `σ_P.twistedNorm y = σ_P.twistedNorm (1 ⊗ δ)` lies in the closure of the points `1 ⊗ y'` with
  `y' ∈ Bˣ` and `σ.twistedNorm y' = σ.twistedNorm δ`.

## Results at the places of `ℚ`

- `denseRange_algebraMap_placeCompletion v`: `ℚ` is dense in `ℚ_v`.
- `isOpenEmbedding_placeUnitsVal v`: the units of `ℚ_v ⊗_ℚ A` form an open subspace.
- `rationalInvolution_twistedNorm y`: the twisted norm for the involution over `ℚ` is
  `D.involution.twistedNorm y`.
- `placeRationalFibrePoints D a v` (definition): the image under `divisionRationalLocalPoint D v`
  (the point `1 ⊗ y` of `G_ℚ(ℚ_v)`) of the units `y` of `A` with `D.involution.twistedNorm y = a`.
- `placeRationalFibrePoints_subset D a v`: these points lie in `placeTwistedFibre D a v`.
- `placeTwistedFibre_subset_closure D δ v`: for `a = D.involution.twistedNorm δ`,
  `placeTwistedFibre D a v ⊆ closure (placeRationalFibrePoints D a v)`.
- `isClosed_range_atPlace_twistedConj D hy v`: if the twisted orbit of `y ∈ G_ℚ(𝔸_ℚ)` is closed,
  so is the local twisted orbit of its component `y_v`.
- `divisionRationalAdelicEquiv_divisionRationalNormOne D y`: the comparison map sends the
  principal norm-one point `divisionRationalNormOne F A y` to `divisionRationalAdelicPoint D y`.
- `isClosed_range_twistedConj_divisionRationalAdelicPoint D hG y`: for `G_d` connected reductive
  (`hG`), the rational point `1 ⊗ y` of `G_ℚ(𝔸_ℚ)` has a closed twisted orbit.
- `isClosed_range_placeTwistedConj D hG δ v hr hy`: if the twisted classes of
  `placeTwistedFibre D a v` have a system of representatives (`hr`), every point of this local
  fibre has a closed local twisted orbit.

## Main results

Assume `G_d` connected reductive, `a = D.involution.twistedNorm δ` unitary (`ha`) and regular
(`hreg : JacquetLanglands.IsRegular F A a`), and that for every place `v` of `ℚ` the twisted
classes of `placeTwistedFibre D a v` have a system of representatives (`hr`).

- `isClosed_range_twistedConj_of_fibre D hG δ ha hreg hr hz`: every `z ∈ G_ℚ(𝔸_ℚ)` with
  `z θ_ℚ(z) = 1 ⊗ a` has a closed twisted orbit.
- `isClosed_divisionTwistedOrbit_of_fibre D hG δ ha hreg hr x hx`: every point `x` of the
  norm-one subgroup of `G_d(𝔸_F)` whose coordinates have the twisted norm of `1 ⊗ δ` has a closed
  twisted orbit `TwistedOrbit θc x` for the continuous involution `θc`.

## Proofs

- `isClosed_range_twistedConj_of_subset_closure`: the union of the orbits of the
  representatives whose class meets `R` is a finite union of closed sets containing `R`, hence
  contains `closure R ⊇ X`; so the orbit of `y` is the orbit of one of these representatives.
- `span_tmul_subset_closure`: induction over the span (`Submodule.span_induction`). The closure
  is closed under addition (continuity of addition) and under multiplication by `c ∈ P`: `c` is a
  limit of elements of `k`, and `r • (1 ⊗ w) = 1 ⊗ (r • w)` for `r ∈ k`
  (`map_mem_closure₂` with continuity of scalar multiplication).
- `mem_closure_baseChangeUnit_fibre`: write `y = c (1 ⊗ δ)`. The twisted norm condition says that
  `c` is fixed by the scalar extension of `x ↦ δ σ(x) δ⁻¹`
  (`AlgebraInvolution.twistedNorm_mul_left_eq_iff`, `twistLinear_baseChangeUnit`). By flatness
  of `P` over `k` (`Module.Flat.eqLocus_lTensor_eq`) the fixed space is the `P`-span of `1 ⊗ V`,
  `V` the fixed space in `B`, so `c` lies in the closure of `1 ⊗ V`. Since the units are open, a
  neighbourhood of `c` in the units contains `1 ⊗ w` with `w ∈ V` nonzero; then `w δ` has the
  twisted norm of `δ` and `1 ⊗ wδ` lies in the given neighbourhood of `y`.
- `isOpenEmbedding_placeUnitsVal`: by cases on `v`, with the topological field structures of
  the completions `w.Completion` (infinite place) and `q.adicCompletion ℚ` (prime `q`), from the
  Library's `Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal`.
- `placeTwistedFibre_subset_closure`: the chart
  `FiniteAlgebraUnits.affinePointsContinuousEquiv D.rationalBasis` identifies `G_ℚ(ℚ_v)` with
  `(ℚ_v ⊗_ℚ A)ˣ`, the local twist with `x ↦ σ_{ℚ_v}(x)⁻¹` and the local fibre with the units of
  twisted norm `1 ⊗ a` (`AlgebraInvolution.twistedNorm_baseChange`); then apply
  `mem_closure_baseChangeUnit_fibre`.
- `isClosed_range_atPlace_twistedConj`: the local orbit of `y_v` is the preimage of the adelic
  orbit of `y` under the continuous map `u ↦ y · ι_v(y_v⁻¹ u)`, `ι_v = ofPlace`.
- `isClosed_range_twistedConj_divisionRationalAdelicPoint`: the principal norm-one point of `y`
  lies in the rational norm-one subgroup, so its twisted orbit in `G_d(𝔸_F)` is closed
  (`isClosed_divisionTwistedOrbit_of_rational`, module `HarrisClozelRationalClosedTwistedOrbit`,
  using that `A` is a division algebra, `isDivision_of_divisionRing`); the comparison map is a
  homeomorphism carrying it to the orbit of `1 ⊗ y`.
- `isClosed_range_placeTwistedConj`: `isClosed_range_twistedConj_of_subset_closure` with
  `R = placeRationalFibrePoints D a v`, whose points have closed local orbits by the two previous
  results (`atPlace_divisionRationalAdelicPoint`).
- `isClosed_range_twistedConj_of_fibre`: let `w` be in the closure of the orbit of `z`. At each
  place the component `w_v` lies in the closure of the local orbit of `z_v`, which is closed, so
  `w_v = h_v z_v θ_v(h_v)⁻¹`. At the primes `q` where the integral fibre conditions hold
  (`eventually_isPlaceIntegralFibre`, module `HarrisClozelPlaceIntegralFibre`) and `z_q`, `w_q`
  lie in the good level (`eventually_atPlace_mem_divisionGoodLevels`), the conjugator can be
  taken in the good level (`exists_mem_divisionGoodLevels_twistedConj_eq`, module
  `HarrisClozelStableFibreClasses`). These are almost all places, so the local conjugators form
  an adelic family (`isUniformlyIntegral_divisionGoodLevels`) and glue (`glue`, `atPlace_glue`)
  to `g ∈ G_ℚ(𝔸_ℚ)` with `w = g z θ_ℚ(g)⁻¹`.
- `isClosed_divisionTwistedOrbit_of_fibre`: the comparison map carries `x` to a point `z` with
  `z θ_ℚ(z) = 1 ⊗ a` (`divisionRationalAdelicEquiv_mul_twist_of_fibre`) and the twisted orbit of
  `x` to the twisted orbit of `z`; the orbit of `x` is the preimage of a closed set under a
  continuous map.

## Origin

Clozel (1991, Section 4.3, printed p. 122 onwards) writes the regular elliptic terms of the
twisted trace formula as sums of twisted orbital integrals over the twisted classes of a regular
norm fibre and compares them with orbital integrals on the unitary group; he uses that these
regular twisted orbits are closed without stating it separately. This module derives the
closedness from the closedness of the twisted orbits of rational points, the density of the
rational points of each local fibre and the finiteness of the local twisted classes; the
derivation is internal.
