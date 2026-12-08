# Decomposition of the Harris forms of trivial positive real character

Lean module: `Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalDecomposition`.

Let `D : CentralSimpleUnitaryData E K A n` be central simple unitary data with Harris signature
charts `C`. Assume `A` is a division algebra (`hD : D.IsDivision`). Write `GG = D.rationalGroupScheme`
for the similitude group scheme over `ℚ` and `𝒜_1` for the Harris automorphic forms of trivial
positive real character, `D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1`.
The module `Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalL2` constructs the injective
linear map `Φ = D.cuspidalL2Map … : 𝒜_1 → L²([GG])`, whose range is the square-integrable
classical cuspidal image `canonicalCuspidalFormL2Image`. This module transports to `𝒜_1` the
discrete decomposition of the cuspidal spectrum of `L²([GG])`. Every irreducible summand
contributes one irreducible piece.

## Setting

The section `Decomposition` fixes the following:

* the smoothness datum `hsmooth : SmoothOfRelativeDimension d GG.X.hom`;
* a matrix representation `rho` of `GG` with closed image (`hrho : IsClosedSubgroup rho`) and `0 < N`;
* `hPD : ParabolicDynamicStatement` and `hG : IsConnectedReductive GG`;
* a maximal compact subgroup `K₀` of `GG(𝔸)` (`hK₀`) whose archimedean factor
  `Kinf = K₀.comap ofInfinite` is the maximal compact subgroup `D.infiniteRealMaximalCompact C`
  of the module `Langlands.Shimura.Unitary.SimilitudeGroupSchemeAutomorphicMaximalCompact`
  (`hK₀inf`). That module's `exists_maximalCompact_infiniteRealMaximalCompact` produces such a
  `K₀`.

`Φ` is `D.cuspidalL2Map` for the archimedean level `Kinf` and the commutator datum
`adelicDifferentialCommutator_of_smooth`. Write the following:

* `R` for right translation `canonicalL2BoundedRightAction hG` on `L²([GG])`;
* `S` for the cuspidal subspace `canonicalFullAEL2CuspidalSubmodule`;
* `Fn` for the `K₀`-finite vectors `canonicalL2FiniteSubmodule hG K₀`;
* `C₁` for the classical cuspidal image.

On `𝒜_1` the module uses three actions:

* `κ` of `Kinf`, which it constructs itself (see below);
* the Lie algebra action `πA = D.automorphicCharacterLieAction` of `𝔤_ℂ`;
* the finite adelic action `σA = D.automorphicCharacterFiniteAction` of `GG(𝔸_f)`.

## Results (namespace `Langlands.Shimura.CentralSimpleUnitaryData`)

### The image of `Φ`

* `infiniteArchimedeanCompact_le_comap_ofInfinite`: the infinite adelic image of the compact
  group `K_c` lies in `Kinf`.
* `range_cuspidalL2Map`: `range Φ = C₁`. This is `mem_range_cuspidalL2Map_iff` of
  `SimilitudeAutomorphicCuspidalL2` at the level `Kinf`.
* `canonicalCuspidalImage_properties`: `C₁ ≤ S ⊓ Fn ⊓ smoothVectors`, and `C₁` is stable under
  `R(k)` for `k ∈ Kinf`, under `R(l)` for `l ∈ GG(𝔸_f)` and under the Lie derivatives. These are
  two items of `groupSchemeCanonicalClassicalCuspidalClassBijection`, the class bijection of
  Getz–Hahn, *An introduction to automorphic representations*, Theorem 9.7.3.
* `cuspidalL2Map_mem_smoothVectors` and `cuspidalL2Map_mem_finite`: every `Φ φ` is a smooth
  vector for `GG(ℝ)`, is cuspidal, and is `K₀`-finite.

### Lie derivatives

* `lieDerivative_cuspidalL2Map`: let `X` be a tangent vector of `GG(𝔸_{ℚ,∞})` at `1`, and let
  `x ∈ 𝔤_ℂ` correspond to `1 ⊗ X` under `D.complexAdelicLieEquiv C hsmooth`. Then the `L²` Lie
  derivative of `Φ φ` along `X` is `Φ (πA x φ)`.

  *Proof.* Pull `φ` back to `GG(𝔸)` to get a left `GG(ℚ)`-invariant finite plot-smooth function
  `f₀`. Its class in `L²` is `Φ φ`, by `coeFn_cuspidalL2Map` and `cuspidalFormL2Functions_apply`.
  `canonicalL2LieDerivative` then computes the `L²` derivative of the smooth vector `Φ φ` as the
  class of the pointwise directional derivative along `X`. The Harris derivative `πA x φ`
  corresponds under `automorphicToSmooth` to the plot-smooth differential
  `finitePlotSmoothDifferentialAction X f₀`. This follows from `automorphicToSmooth_automorphicLie`,
  the enveloping-algebra comparison `finitePlotSmoothToSmooth_envelopingAction` and
  `actualAdelicComplexDifferential_tmul`. That differential is the same directional derivative
  (`evaluate_finitePlotSmoothDifferentialAction`), and the two classes agree almost everywhere.

### The action `κ` of `Kinf`

* `cuspidalL2Map_injective'`: `Φ` is injective.
* `range_cuspidalL2Map_stable`: `range Φ` is stable under `R(k)` for `k ∈ Kinf`.
* `cuspidalKOperator`, `cuspidalKAction`: the operator `κ(k) = Φ⁻¹ ∘ R(k) ∘ Φ` on `𝒜_1`, built
  with `LinearEquiv.ofInjective`, and the representation `κ` of `Kinf` that these operators form.
* `cuspidalL2Map_cuspidalKOperator`, `cuspidalL2Map_cuspidalKAction`: `Φ (κ k φ) = R(k) (Φ φ)`.
* `cuspidalKAction_eq_automorphicCharacterKAction`: on the image of `K_c`, `κ` is the action
  `D.automorphicCharacterKAction` of `K_c` on `𝒜_1`. This uses `cuspidalL2Map_kAction`.
* `cuspidalL2Map_finiteAction'`: `R(l) (Φ φ) = Φ (σA l φ)` for `l ∈ GG(𝔸_f)`, read through
  `D.finiteAdelicPointsContinuousEquiv`.
* `ofFinite_mul_ofInfinite`: finite and infinite adelic points commute in `GG(𝔸)`.
* `cuspidalKAction_finiteAction`: `κ` commutes with `σA`.

### The decomposition

* `hilbertOccurrence_inf_finite`: let `V ≤ S` be an irreducible closed `R`-invariant subspace
  (`Langlands.Analysis.IsIrreducibleSubrepresentation`). Then `V ⊓ Fn` lies in `C₁` and is
  stable under `Kinf`, `GG(𝔸_f)` and the Lie derivatives. It is nonzero, it has no stable
  subspaces other than `0` and itself, and it is dense in `V`. This is the class-bijection item
  for `V`.
* `mem_comap_cuspidalL2Map_iff`: `φ ∈ Φ⁻¹(V)` exactly when `Φ φ ∈ V ⊓ Fn`.
* `cuspidalL2Map_lie_mem`: let `M ≤ L²([GG])` be stable under the Lie derivatives. If `Φ φ ∈ M`,
  then `Φ (πA x φ) ∈ M` for all `x ∈ 𝔤_ℂ`. The proof writes `complexAdelicLieEquiv x` as a sum
  of pure tensors `z ⊗ X = z • (1 ⊗ X)` and applies `lieDerivative_cuspidalL2Map`.
* `isInternal_of_iSupIndep`: an independent family of subspaces of `𝒜_1` with supremum `⊤` is an
  internal direct sum. This is Mathlib's `DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top`
  specialised to `𝒜_1`.
* `exists_cuspidalDecomposition`: there are a type `T` and subspaces `V t` of `L²([GG])` with
  the following properties:
  * each `V t` is an irreducible closed `R`-invariant subspace of `S`;
  * `Φ` maps `W t = Φ⁻¹(V t)` onto `V t ⊓ Fn`;
  * `V t ⊓ Fn` is dense in `V t`;
  * `𝒜_1` is the internal direct sum of the `W t`;
  * each `W t` is nonzero and stable under `κ`, `πA` and `σA`;
  * the only subspaces of `W t` stable under all three are `0` and `W t`.

  *Proof.* Take for `V` the irreducible summands of `canonicalFullAEL2CuspidalDiscreteDecomposition`,
  indexed by themselves. They are pairwise orthogonal. Their pullbacks under the injective `Φ`
  are therefore independent: an orthogonal family is independent, and `comap Φ` is monotone. For
  spanning, follow `groupSchemeCanonicalClassicalCuspidalClassBijectionProof`: the summands,
  restricted to `S`, form a Hilbert sum (`IsHilbertSum.mkInternal`) of `G(𝔸)`-invariant pieces.
  `groupSchemeCanonicalCuspidalAlgebraicDecomposition` then gives two facts about a classical
  cuspidal vector `Φ φ`: each of its orthogonal projections lies in `C₁ = range Φ`, and finitely
  many of them sum to `Φ φ`. Pulling back gives `φ` as a finite sum of elements of the `W t`.
  The equality `Φ(W t) = range Φ ⊓ V t = V t ⊓ Fn` uses `hilbertOccurrence_inf_finite` and
  `C₁ ≤ Fn`. For stability and irreducibility, the identities above carry a subspace
  `M ≤ W t` that is stable for `κ`, `πA` and `σA` to a subspace `Φ(M) ≤ V t ⊓ Fn` that is stable
  for `Kinf`, `GG(𝔸_f)` and the Lie derivatives. `hilbertOccurrence_inf_finite` gives
  `Φ(M) = 0` or `Φ(M) = V t ⊓ Fn`, and injectivity of `map Φ` concludes.
