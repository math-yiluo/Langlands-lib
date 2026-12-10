# Normalized induced representations of nonzero representations are nonzero

The module `Langlands.Representation.RealReductive.InductionNontrivial` proves that the
normalized induced representation of a nonzero Hilbert representation is nonzero.

## Setting

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group with maximal compact subgroup
`K = R.maximalCompact` and normalized Haar measure `dk = R.maximalCompactHaar`. Let
`P : ParabolicPair R` be a parabolic pair with `M = P.zeroLeviSubgroup`, let `σ` be a Hilbert
representation of `M` on `E = σ.Space`, and let `ν ∈ 𝔞*_ℂ` (`P.ComplexDual`). The space
`P.normalizedInductionSpace σ ν` of the normalized induced representation
`P.normalizedInduction σ ν` (modules `Induction` and `InducedRepresentation`; Knapp 1986,
Ch. VII, §1, (7.2), printed p. 168) is the closure in `L²(K, E)` of the restrictions to `K` of
the smooth vectors `F : G → E` with `F(g m a n) = a^{-(ν+ρ)} σ(m)⁻¹ F(g)`.

## Results

* `ParabolicPair.exists_isCompactCovariant_ne_zero`: if `v ≠ 0` in `E`, there is a continuous
  `ψ : K → E` with `ψ(k m) = σ(m)⁻¹ ψ(k)` for all `k ∈ K` and `m ∈ K ∩ M`
  (`P.IsCompactCovariant σ ψ`, module `InductionExtension`) and `ψ(1) ≠ 0`.
* `ParabolicPair.nontrivial_normalizedInductionSpace_of_nontrivial`: if `E` is nontrivial, so is
  `P.normalizedInductionSpace σ ν`.
* `ParabolicPair.nontrivial_normalizedInduction`: if `E` is nontrivial, so is the space
  `(P.normalizedInduction σ ν).Space`, which is `P.normalizedInductionSpace σ ν` by definition.

No hypothesis on `R` beyond the standing ones is used: neither connected real points nor a bound
on the split rank.

## Proof

*A nonzero covariant function.* Let `v ≠ 0` in `E`. The function `r(m) = Re ⟪v, σ(m) v⟫` is
continuous on the compact group `K ∩ M` (`P.compactLevi`, a closed subgroup of `K`, module
`InductionDensity`), because `σ` is jointly continuous. The group `K` is compact and Hausdorff,
hence normal, so by the Tietze extension theorem (`ContinuousMap.exists_extension`) there is a
continuous `b : K → ℝ` with `b(m) = r(m)` for `m ∈ K ∩ M`. Put `φ(k) = b(k) v`, a continuous
function `K → E`, and let `ψ` be its average over `K ∩ M` for the normalized Haar measure `dm`
of `K ∩ M` (`P.compactAverageMap σ φ`, module `InductionDensity`):

`ψ(k) = ∫_{K ∩ M} σ(m) φ(k m) dm`.

The function `ψ` is continuous and covariant (`continuous_compactAverage`,
`isCompactCovariant_compactAverage`, by the left invariance of `dm`). At `k = 1` only the values
of `b` on `K ∩ M` enter: `ψ(1) = ∫_{K ∩ M} r(m) σ(m) v dm`. Taking the inner product with `v`
under the integral (`integral_inner`) and then real parts (`integral_re`),

`Re ⟪v, ψ(1)⟫ = ∫_{K ∩ M} r(m) Re ⟪v, σ(m) v⟫ dm = ∫_{K ∩ M} r(m)² dm`.

The integrand `r²` is continuous and nonnegative, and `r(1) = ‖v‖² > 0`. A Haar measure charges
every nonempty open set, so the integral is positive
(`Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero`). Hence `ψ(1) ≠ 0`.

*A nonzero vector of the induced representation.* By `toLp_mem_normalizedInductionSpace`
(module `InductionSmoothing`) the class of the continuous covariant `ψ` in `L²(K, E)` lies in
`P.normalizedInductionSpace σ ν`. This class is nonzero: the map from continuous functions to
their classes in `L²(K, dk)` is injective because `dk` charges every nonempty open set
(`ContinuousMap.toLp_injective`), and `ψ ≠ 0`.

## Source and route

The induced representation and its compact picture are those of Knapp, *Representation Theory
of Semisimple Groups: An Overview Based on Examples* (Princeton, 1986), Ch. VII, §1, (7.2),
printed pp. 168–169: restriction to `K` identifies the induced picture with functions on `K`
satisfying `f(k m) = σ(m)⁻¹ f(k)` for `m ∈ K ∩ M`. The page of `InducedCartanCharacterReductionStatement` sketches a different
argument, averaging a smooth compactly supported function on `G` over `MAN`; the proof here
averages over the compact group `K ∩ M` in the compact picture instead, and obtains smooth
vectors from the result of the module `InductionSmoothing`, whose proof smooths by convolution
on `G`.
