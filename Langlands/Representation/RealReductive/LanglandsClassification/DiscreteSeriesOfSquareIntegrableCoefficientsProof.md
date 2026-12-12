# Discrete series from square-integrable coefficients: the proof

Lean module:
`Langlands.Representation.RealReductive.LanglandsClassification.DiscreteSeriesOfSquareIntegrableCoefficientsProof`.

Main theorem: `Langlands.RealReductive.discreteSeriesOfSquareIntegrableCoefficients R :
DiscreteSeriesOfSquareIntegrableCoefficientsStatement.{u, v, w, w', z} R`, for every linear real
reductive group `R : RealReductiveGroup 𝔸 G`. The statement is explained in
`DiscreteSeriesOfSquareIntegrableCoefficientsStatement.md`: for `R` of inner type with
`⁰G = G`, an irreducible admissible `(𝔤_ℂ, K)`-module `X` isomorphic to the Harish-Chandra module
of a Hilbert representation `π` whose smooth `K`-finite coefficients are square integrable on
`⁰G` is the Harish-Chandra module of an irreducible discrete series representation, with carrier
in any universe.

## Auxiliary results

* `small_hilbertSpace_of_isIrreducible`: the space of a topologically irreducible Hilbert
  representation of `G` is `Small.{0}`. It is separable
  (`separableSpace_of_isTopologicallyIrreducible`, as `G` is second countable), and `x ↦ (dist x sₙ)ₙ`
  for a dense sequence `(sₙ)` is injective into `ℕ → ℝ`.
* `exists_isIrreducibleDiscreteSeries_of_memLp`: an irreducible unitary Hilbert representation
  `H` of `G` whose matrix coefficients `g ↦ ⟪x, H(g) y⟫` on `⁰G` are all square integrable for a
  Haar measure `μ` gives, in every carrier universe `w`, an irreducible discrete series
  representation `σ` whose Harish-Chandra module is isomorphic to that of `H`. The carrier of `H`
  is `Small.{w}`; `σ` is the transport of `H` to `Shrink.{w} H.Space` with the inner product pulled
  back along `Shrink.linearEquiv` (`HilbertRepresentation.transport`). Irreducibility and
  unitarity are transported; admissibility is `R.isAdmissible_of_isIrreducible_isUnitary`; the
  coefficients of `σ` are those of `H`; the Harish-Chandra modules are identified by
  `FrechetRepresentation.harishChandraSpaceEquivOfIntertwining`.
* `isIrreducibleGKModule_of_linearEquiv`, `isAdmissibleGKModule_of_linearEquiv`: irreducibility
  and admissibility of `(𝔤, K)`-modules pass along a linear isomorphism intertwining the actions.
  Admissibility: the isomorphism induces an injective map between the spaces of `K`-intertwiners
  from each finite-dimensional representation `τ` (`gkIntertwiners`).
* `lieAction_mem_of_tmul_one`, `map_lieAction_of_tmul_one`: a subspace stable under `π(1 ⊗ Y)`
  for all `Y ∈ 𝔤` is stable under all of `𝔤_ℂ = ℂ ⊗_ℝ 𝔤`, and a linear map commuting with all
  `π(1 ⊗ Y)` commutes with the action of `𝔤_ℂ` (induction on tensors, `c ⊗ Y = c • (1 ⊗ Y)`).
* `inner_add_inner_eq_zero_of_hasLieDerivativeFrechet` from `ZeroGroupHarishChandraModule`
  gives infinitesimal unitarity. If `a'` and
  `c'` are the derivatives of `a` and `c` along `X`, then `⟪a', c⟫ + ⟪a, c'⟫ = 0`. The function
  `t ↦ ⟪H(exp tX) a, H(exp tX) c⟫` is constant, and its derivative at `0` is the left side
  (`hasDerivAt_action_exp_zero`, `HasDerivAt.inner`).
* `IsUnitaryGlobalization.map_compactAction`, `IsUnitaryGlobalization.map_lieAction`: the
  isomorphism `e` of a unitary globalization carries the given actions of `K` and `𝔤_ℂ` to the
  standard actions `harishChandraKAction`, `harishChandraLieAction` on the Harish-Chandra space.

## Proof of the main theorem

Let `V = harishChandraSpace R π.toFrechet` with the given actions `(ρ, dπ)`. Write `ι` for the
inclusion `⁰G → G` and `φ` for its inverse (`⁰G = G`). Under `R.IsInnerType` the Haar measure `μ`
is right invariant and inversion invariant (`isMulRightInvariant_zeroGroup_haar`,
`isInvInvariant_zeroGroup_haar`); `⁰G` is locally compact, second countable and metrizable.

1. `V` is irreducible and admissible, as it is isomorphic to `X`. Choose `x₀ ≠ 0` in `V`.
2. The coefficient map `A : V → L²(⁰G, μ)`, `A u = class of g ↦ ⟪x₀, π(g) u⟫`
   (`coefficientLpOn`, module `RightRegularCoefficientMap`), is linear. With
   `H₂ = rightRegularAlong μ φ hφ`, the right regular representation of `G` on `L²(⁰G, μ)`:
   `H₂(k) (A u) = A (ρ(k) u)` for `k ∈ K` (`coefficientLp_action`), and `A (dπ(1 ⊗ Y) u)` is the
   derivative of `A u` along `Y` (`hasLieDerivativeFrechet_coefficientLp`).
3. `A` is injective. Its kernel is stable under `K` and under the `dπ(1 ⊗ Y)` (a derivative of
   `0` is `0`, by uniqueness of limits), hence a `(𝔤, K)`-submodule, so it is `0` or `V`. It is
   not `V`: the coefficient `g ↦ ⟪x₀, π(g) x₀⟫` is continuous, so if it vanished almost
   everywhere it would vanish identically (`Continuous.ae_eq_iff_eq`, `μ` charges open sets), but
   its value at `1` is `‖x₀‖² ≠ 0`.
4. `b(x, y) = ⟪A x, A y⟫` is a positive definite Hermitian form on `V`, `K`-invariant because `H₂`
   is unitary, and skew under `𝔤` by step 2 and
   `inner_add_inner_eq_zero_of_hasLieDerivativeFrechet` applied in `H₂`. `V` is finitely
   generated (by `x₀`, as it is irreducible).
5. `unitaryGlobalization` gives a unitary Hilbert representation `H` of `G` and an isomorphism
   `e : V ≃ harishChandraSpace R H.toFrechet` with `IsUnitaryGlobalization R ρ dπ b H e`.
   `IsUnitaryGlobalization.exists_linearIsometry_intertwiner` (module
   `GlobalizationIsometricIntertwiner`), applied to `j₂ = A`, gives a linear isometry
   `U : H → L²(⁰G, μ)` with `U H(g) = H₂(g) U`.
6. The Harish-Chandra module of `H` is irreducible (it is isomorphic to `V` through `e`), so `H` is
   irreducible (`HilbertRepresentation.isIrreducible_of_harishChandra`).
7. Restrict `H` to `⁰G` along `ι`: the restriction is irreducible (every `g ∈ G` is `ι (φ g)`) and
   unitary. `U` is nonzero (it is an isometry on a nonzero space) and intertwines the restriction
   with right translation on `L²(⁰G, μ)`, so `rightRegularSquareIntegrability` shows that all
   matrix coefficients of `H` are square integrable on `⁰G`.
8. `exists_isIrreducibleDiscreteSeries_of_memLp` produces the irreducible discrete series `σ` in
   the required universe, and `X ≅ V ≅ HC(H) ≅ HC(σ)` by `hXeq`, `e` and the transport.

## Source

A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, 2nd ed., Mathematical Surveys and Monographs 67, AMS, 2000, Chapter IV,
Lemma 1.9, printed pp. 77–78. As in the source, the `K`-finite vectors are mapped into `L²(⁰G)`
by their coefficients against a fixed vector, and the representation is realized inside the right
regular representation. The Lean proof obtains the unitary representation from the invariant form
`⟪A x, A y⟫` through the unitary globalization theorem and maps it isometrically into `L²(⁰G)`,
instead of taking the closure of the image of `A` in `L²(⁰G)` directly.
