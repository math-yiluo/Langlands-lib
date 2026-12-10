# Continuous covariant functions are dense in the compact picture

The module `Langlands.Representation.RealReductive.InductionDensity` works with a linear real
reductive group `R : RealReductiveGroup 𝔸 G`, a parabolic pair `P : ParabolicPair R` and a
Hilbert representation `σ` of `M = P.zeroLeviSubgroup` on `E = σ.Space`. The maximal compact
subgroup `K = R.maximalCompact` carries its normalized Haar measure `dk = R.maximalCompactHaar`
(module `Induction`).

The compact picture of the normalized induced representation (Knapp 1986, *Representation
Theory of Semisimple Groups*, Ch. VII, printed p. 169) is the closed subspace
`V = P.normalizedInductionCompact σ` of `L²(K, E)` of the classes `f` with
`f(k m) = σ(m)⁻¹ f(k)` for almost every `k ∈ K`, for each `m ∈ K ∩ M`
(`mem_normalizedInductionCompact_iff`, module `Induction`). A function `ψ : K → E` is *covariant*,
`P.IsCompactCovariant σ ψ` (module `InductionExtension`), if `ψ(k m) = σ(m)⁻¹ ψ(k)` for all
`k ∈ K` and `m ∈ K ∩ M`. The main result of the module is that the continuous covariant
functions are dense in `V`.

## Definitions

In the namespace `Langlands.RealReductive.ParabolicPair`:

- `compactLevi : Subgroup R.maximalCompact`: the group `K ∩ M`, as the preimage of `M` in `K`.
  It is closed in `K` (`isClosed_compactLevi`), hence compact; it is second countable.
- `compactLeviMeasurableSpace`: the Borel σ-algebra of `K ∩ M` (a reducible definition, used as
  a local instance together with `compactLeviBorelSpace`).
- `compactLeviHaar`: the normalized Haar measure `dm` of `K ∩ M`, `Measure.haarMeasure ⊤`; it is
  a Haar measure and a probability measure.
- `compactLeviToZeroLevi : K ∩ M →* M`: the inclusion, continuous
  (`continuous_compactLeviToZeroLevi`).
- `compactAverage σ φ`: for continuous `φ : K → E`, the average
  `(A φ)(k) = ∫_{K ∩ M} σ(m) φ(k m) dm`; `compactAverageMap σ φ` is the same function as an
  element of `C(K, E)`.
- `compactLeviTranslate σ m`: for `m ∈ K ∩ M`, the bounded operator `T_m f = σ(m) f(· m)` on
  `L²(K, E)`, the composite of the right translation by `m` (which preserves `dk`) and the
  pointwise application of `σ(m)`.

## Results

- `exists_norm_compactLevi_le`: there is `C ≥ 0` with `‖σ(m)‖ ≤ C` for all `m ∈ K ∩ M`. For each
  `v ∈ E` the orbit map `m ↦ σ(m) v` is continuous on the compact group `K ∩ M`, so it is
  bounded; the Banach–Steinhaus theorem (`banach_steinhaus`) gives the uniform bound.
- `continuous_compactAverage`, `integrable_compactAverage_integrand`: the integrand
  `(k, m) ↦ σ(m) φ(k m)` is jointly continuous, so `A φ` is continuous
  (`continuous_parametric_integral_of_continuous`).
- `isCompactCovariant_compactAverage`: `A φ` is covariant. For `m₀ ∈ K ∩ M`, substituting
  `m ↦ m₀ m` in the integral, by the left invariance of `dm`, gives
  `(A φ)(k m₀) = ∫ σ(m₀⁻¹ m) φ(k m) dm = σ(m₀)⁻¹ (A φ)(k)`; the operator `σ(m₀)⁻¹` commutes
  with the Bochner integral.
- `coeFn_compactLeviTranslate`, `norm_compactLeviTranslate_le`: `T_m f` is almost everywhere
  `k ↦ σ(m) f(k m)`, and `‖T_m f‖ ≤ C ‖f‖` whenever `‖σ(m)‖ ≤ C` on `K ∩ M`.
- `compactLeviTranslate_of_mem`: `T_m f = f` for `f ∈ V` and `m ∈ K ∩ M`, since
  `f(k m) = σ(m)⁻¹ f(k)` almost everywhere.
- `inner_compactLeviTranslate_toLp`: for continuous `φ` and `g ∈ L²(K, E)`,
  `⟪T_m φ, g⟫ = ∫_K ⟪σ(m) φ(k m), g(k)⟫ dk`.
- `integrable_compactAverage_inner`, `integrable_inner_compactLeviTranslate`: the function
  `(k, m) ↦ ⟪σ(m) φ(k m), g(k)⟫` is integrable for `dk × dm`; it is bounded by
  `C ‖φ‖_∞ ‖g(k)‖`, and `g` is integrable on the probability space `K`.
- `inner_toLp_compactAverage`: `⟪A φ, g⟫ = ∫_{K ∩ M} ⟪T_m φ, g⟫ dm` in `L²(K, E)`. The inner
  product `⟪(A φ)(k), g(k)⟫` is the integral over `m` of `⟪σ(m) φ(k m), g(k)⟫` (the inner product
  with a fixed vector commutes with the Bochner integral, `integral_inner`, together with complex
  conjugation, `integral_conj`); Fubini's theorem (`integral_integral_swap`) exchanges the two
  integrals.
- `norm_toLp_compactAverage_sub_le`: if `0 ≤ C` and `‖σ(m)‖ ≤ C` on `K ∩ M`, then
  `‖A φ - f‖ ≤ C ‖φ - f‖` in `L²(K, E)` for every continuous `φ` and every `f ∈ V`. Put
  `h = φ - f` and `g = A φ - f`. Since `T_m f = f` and `dm` is a probability measure,
  `⟪g, g⟫ = ∫_{K ∩ M} ⟪T_m h, g⟫ dm`, hence `‖g‖² ≤ C ‖h‖ ‖g‖`, which gives `‖g‖ ≤ C ‖h‖`.
  The representation `σ` need not be unitary, so `A` is in general not an orthogonal projection;
  the estimate uses only the bound `C`.
- `exists_isCompactCovariant_dist_lt`: for `f ∈ V` and `ε > 0` there is a continuous covariant
  `ψ : K → E` whose class in `L²(K, E)` lies within `ε` of `f`. Choose a continuous `φ` within
  `ε / (C + 1)` of `f` (the continuous functions are dense in `L²(K, E)` for the regular measure
  `dk`, `ContinuousMap.toLp_denseRange`) and take `ψ = A φ`.
- `normalizedInductionCompact_le_of_forall`: a closed subspace `W` of `L²(K, E)` that contains
  the classes of all continuous covariant functions contains `V`.

## Source

The compact picture and its covariance condition are those of Knapp 1986, Ch. VII, §1. The
averaging over `K ∩ M` is the standard construction of covariant functions from arbitrary ones;
the Lean proof follows the argument described above.
