# Compact descent witnesses for an open subgroup of the units

The module `Langlands.BaseChange.SubgroupCharacter.SubgroupCompactDescent` carries three steps
of the compact analysis of a semisimple descent over to an open subgroup `K` of the unit group
of a finite-dimensional ultrametric normed algebra `A`. The Library carries out these steps for
a group `H` into which all of `Aˣ` embeds openly (`ambientNormTraceSmoothing`,
`compactSemisimpleDescentPushforward`, `compactNormDescentWitness`). They do not apply to `K`,
because `Aˣ` does not embed into `K`. The intended case is `A = M_n(F)` and `K = det⁻¹(N)` for
an open subgroup `N` of finite index in `Fˣ`. The descent itself is the module
`Langlands.BaseChange.SubgroupCharacter.SubgroupSemisimpleDescent`, whose map
`subgroupSliceConjugation α K s : K × U_K → K`, `(g, y) ↦ g (s (1 + y)) g⁻¹`, and slice domain
`U_K = subgroupConjugationDomain α K` are used below.

## Norm congruence levels inside `K`

For a normed ring `A` with ultrametric norm and `0 < r < 1`, the Library's
`normUnitOpenSubgroup r` is the open subgroup `{k ∈ Aˣ : ‖k - 1‖ ≤ r}` of `Aˣ`, with underlying
subgroup `normUnitCongruence r`.

- `subgroupNormUnit K r` is its preimage in `K`, an open subgroup of `K`
  (`mem_subgroupNormUnit`: `x ∈ subgroupNormUnit K r` exactly when `‖x - 1‖ ≤ r`).
- `subgroupNormUnitEquiv K r hKr`, given `hKr : normUnitCongruence r ⊆ K`, is the isomorphism of
  topological groups `normUnitOpenSubgroup r ≃ₜ* subgroupNormUnit K r` that keeps each unit.
- `isCompact_subgroupNormUnit`: under `hKr` and for `A` proper, `subgroupNormUnit K r` is compact.
- `exists_normUnitCongruence_subset_subgroup`: for `A` complete and `K` open there is `ε > 0`
  with `normUnitCongruence r ⊆ K` for all `0 < r ≤ ε`, `r < 1`.

## Smoothing by compact trace sums

`SubgroupNormTraceSmoothingStatement K he ν` has as parameters a nontrivially normed field `F`
with ultrametric norm and characteristic zero, complete; a normed `F`-algebra `A` with
ultrametric norm, proper, finite-dimensional, second countable, with a compact open exhaustion
(`CompactOpenExhaustion A`) and Borel σ-algebras on `A` and `Aˣ`; a subgroup `K` of `Aˣ` that
is Hausdorff, locally compact and totally disconnected, with a Borel σ-algebra; a self-dual
bicharacter `e` of `A` (`IsSelfDualBicharacter e`, witness `he`); and a Haar measure `ν` on `K`.
It asserts: if `K` is open in `Aˣ`, the Library's `ExponentialProductStraighteningStatement F A`
holds and `e` is invariant under simultaneous conjugation by `Aˣ`, then there are `c ≥ 1` and
`ε > 0` with `max 1 ‖1‖ · c ε < 1` such that for every `0 < r ≤ ε` with `r < 1`, `c r < 1` and
`normUnitCongruence r ⊆ K`, and every test `f` on `K`, there are `0 < s < 1`, a finite family of
points `z_j` in the annihilator under `e` of the ball of radius `s`, finite character orbits
`O_j`, finite-dimensional smooth representations `τ_j` of `K' = subgroupNormUnit K r` and a
constant `a` such that

- `O_j` is the orbit `latticeCharacterOrbit he L B z_j` of the lattice `L` = closed ball of
  radius `r` under the enlarged congruence group `B = normUnitCongruence (c r)`;
- the character of `τ_j` at the image under `subgroupNormUnitEquiv` of a unit `k` of
  `normUnitOpenSubgroup r` with `k = exp x`, `x ∈ L`, is `∑_{χ ∈ O_j} χ(x)`;
- right convolution with `∑_j a · compactTraceCosetTest K' (τ_j) 1` fixes `f`.

`subgroupNormTraceSmoothing K he μ ν` proves it for any additive Haar measure `μ` on `A` (an
extra argument of the theorem; the statement does not depend on it). The proof takes `c` and
`ε` from the Library's `normUnitLevelTraceExpansion`. It chooses a compact open subgroup `U` of
`K` under which `f` is right invariant (`Hecke.TestFunction.commonCompactOpenBiInvariance`), a
norm level `s` with `normUnitCongruence s ⊆ U`, and the finite trace expansion of the indicator
of the level `r ∩ s` from `normUnitLevelTraceExpansion`. The representations are moved from
`normUnitOpenSubgroup r` to `K'` through `subgroupNormUnitEquiv`. The auxiliary
`traceSum_smooths` shows that a finite sum of compact traces whose characters add up to `n`
times the indicator of a compact open subgroup `J ≤ K'` is `n · vol(J)` times the normalized
indicator of `J`, so that with `a = vol(J)⁻¹ / n` its right convolution fixes every test right
invariant under `J`.

## The compact slice

Let now `F` be a proper nontrivially normed field and `A` a finite-dimensional normed `F`-algebra
with ultrametric norm, `α : A ≃ₐ[F] A`, `S = adjointFixedAlgebra α` with the induced ultrametric
norm (proper), and `U = adjointConjugationDomain α`. For `0 < t < 1` let
`M = normUnitCongruence t` in `Sˣ`.

- `fixedUnit_mem_normUnitCongruence`: the image in `Aˣ` of a unit in `M` lies in the level `t`
  of `Aˣ`.
- `subgroupNormSliceHom α K t htK : M →* K`, given `htK : normUnitCongruence t ⊆ K` in `Aˣ`, is
  the inclusion; it is continuous (`continuous_subgroupNormSliceHom`).
- `subgroupNormSlice α K t htK htU : M → U_K`, given also `htU : closedBall 0 t ⊆ U` in `S`,
  sends `m` to `m - 1`. It is the Library's `adjointNormSlice` with its values in `U_K`, because
  `1 + (m - 1) = m ∈ K` (`adjointSliceUnit_adjointNormSlice`). For `A` complete and `K` open it is
  an open embedding (`isOpenEmbedding_subgroupNormSlice`).
- `subgroupSliceConjugation_compact`: for an open subgroup `K'` of `K` and `s ∈ K`,
  `subgroupSliceConjugation α K s ∘ (val × subgroupNormSlice) = compactSliceConjugation K' ι s`,
  where `ι = subgroupNormSliceHom` and `compactSliceConjugation K' ι s (k, m) = k (s ι(m)) k⁻¹`
  is the Library's compact slice map.

`openEmbeddingTestExtension_id` records that extension of tests along the identity map is the
identity.

## The compact pushforward

`SubgroupCompactDescentPushforwardStatement α K s μK ρ P D T` has as parameters `F`, `A`, `α` as
in the previous section with `A` complete; Borel σ-algebras on `Aˣ`; σ-algebras on `S` and `Sˣ`
(without Borel hypotheses); a subgroup `K` with `s ∈ K`; a measure `μK` on `K` finite on compact
sets; an additive Haar measure `ρ` on `S`; a linear map `P` from tests on `K × U_K` to tests on
`K`; a distribution `D` on `K`; and a distribution `T` on `U_K`. It asserts: if `K` is open, `α`
is conjugation by `s` on units, `P` is a test pushforward of `subgroupSliceConjugation α K s`
for `μK` tensored with the restriction of `ρ` to `U_K`, and `D ∘ P` equals integration against
`μK` tensored with `T`, then for every open subgroup `K'` of `K` and every `0 < t < 1` with
`htK` and `htU` as above there is a linear map `Q` from tests on `K' × M` to tests on `K` that
is a test pushforward of `compactSliceConjugation K' ι s` from the product of the restriction
of `μK` to `K'` and the pullback of `ρ` along `m ↦ m - 1` (`normUnitCoordinate`) to `μK`, with

`D (Q (f ⊗ g)) = (∫_{K'} f dμK) · T (openEmbeddingTestExtension g)`

for all tests `f` on `K'` and `g` on `M`, the extension being along `subgroupNormSlice`.

`subgroupCompactDescentPushforward` proves it when moreover `A` is second countable, `S` and
`Sˣ` carry their Borel σ-algebras and `μK` is s-finite. The proof applies the Library's
`restrictedDescentPushforward` with the open embeddings `val : K' → K` and `subgroupNormSlice`
on the source and the identity on the target, and rewrites the composite map by
`subgroupSliceConjugation_compact` and the pulled-back measure by `Measure.comap_comap`.

## The compact trace witness

`SubgroupCompactNormDescentWitnessStatement α K s ν ρ π hπ he P T` has as parameters a proper
nontrivially normed field `F` with ultrametric norm and characteristic zero; a normed `F`-algebra
`A` with ultrametric norm, complete, proper, finite-dimensional, second countable, with a compact
open exhaustion and Borel σ-algebras on `A` and `Aˣ`; `α`; a subgroup `K` of `Aˣ` that is locally
compact and totally disconnected, with `s ∈ K`; Borel σ-algebras on `S` and `Sˣ`; a
right-invariant Haar measure `ν` on `K`; an additive Haar measure `ρ` on `S`; an admissible
representation `π` of `K` on a complex vector space `W` (witness `hπ`), with character
distribution `D = Character.distribution ν π hπ`; a self-dual bicharacter `e` of `A`; a linear map
`P` from tests on `K × U_K` to tests on `K`; and a distribution `T` on `U_K`. It asserts: if `K`
is open, `α` is conjugation by `s` on units, `ExponentialProductStraighteningStatement F A`
holds, `e` is invariant under conjugation by `Aˣ`, `π` is irreducible, `P` is a test pushforward
of `subgroupSliceConjugation α K s` for `ν` tensored with the restriction of `ρ` to `U_K`, and
`D ∘ P` is integration against `ν` tensored with `T`, then there are `c ≥ 1`, `ε > 0` and
`d > 0` with `max 1 ‖1‖ · c ε < 1` such that the following holds for all `0 < r ≤ ε` with
`r < 1` and `c r < 1`, all `0 < t ≤ d` with `t < 1`, with `normUnitCongruence r ⊆ K`,
`normUnitCongruence t ⊆ K` and `closedBall 0 t ⊆ U`. Put `K' = subgroupNormUnit K r`,
`M = normUnitCongruence t` in `Sˣ` and `ι = subgroupNormSliceHom`. For every finite-dimensional
smooth representation `σ` of `M` such that `T` does not vanish on the extension along
`subgroupNormSlice` of the compact trace test of `σ`, there are a point `z` of `A`, a finite
character orbit `O = latticeCharacterOrbit he L B z` (with `L` and `B` as in the smoothing
statement) and a finite-dimensional smooth representation `τ` of `K'` with

- the exponential character formula `χ_τ(E k) = ∑_{χ ∈ O} χ(x)` for `k = exp x`, `x ∈ L`, where
  `E = subgroupNormUnitEquiv`;
- a nonzero intertwiner from `τ` restricted along `ι` (`compactSliceRestriction`) to `σ`
  restricted to `ι⁻¹(K')`;
- a point `m ∈ M` such that, with `y = s ι(m)`, `D` does not vanish on the compact trace test of
  `τ` translated to `y` (`compactTraceCosetTest K' τ y`), `τ` has a nonzero intertwiner with its
  conjugate by `y` on `K' ∩ y K' y⁻¹` (`conjugateIntersection`, `conjugateIntersectionTransport`),
  and for every open subgroup `K₁` of `K` on which `π` has a nonzero fixed vector there is
  `g ∈ K` such that `τ` has a nonzero fixed vector on `conjugateIntersection K₁ K' g`.

`subgroupCompactNormDescentWitness` proves it with no further hypotheses. The proof follows the
Library's `compactNormDescentWitness` with `H = K` and the inclusion in place of `i`: `c` and `ε`
come from `subgroupNormTraceSmoothing`, `d` from the Library's `exponentialCongruenceHaar` (so
that the pulled-back measure on `M` is a Haar measure), and `Q` from
`subgroupCompactDescentPushforward`. Evaluating `Q` at the constant test on the compact group
`K'` tensored with the trace test of `σ` gives `vol(K') · T(…) ≠ 0`. Smoothing that test by
`subgroupNormTraceSmoothing` and applying the Library's
`compactTraceDescentWitness_of_finiteSmoothing` gives `τ`, the intertwiner and `m`. The
Library's `compactTraceSelfIntertwining` and `compactTypeAdmissibility`, which hold for any
locally compact totally disconnected group, give the last two properties.

## Origin

These are the steps of the compact analysis of the descended distribution in Clozel,
*Characters of non-connected, reductive p-adic groups*, Canad. J. Math. 39 (1987), Lemma 5 and
§3.6, printed pp. 154 and 158–159 (https://doi.org/10.4153/CJM-1987-008-3): the smoothing of a
compact test by trace sums of a small congruence subgroup and the pairing of a nonzero slice
trace with a nonzero character value. The Library formalizes them for a group containing all of
`Aˣ`. Here the group is the open subgroup `K` itself. The congruence subgroups of `Aˣ` of small
radius lie in `K`, so the same arguments apply after replacing the image of a congruence
subgroup under an embedding of `Aˣ` by its preimage in `K` (`subgroupNormUnit`), and the
slice inclusion by its corestriction to `K` (`subgroupNormSliceHom`).
