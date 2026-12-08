# Closures in `L²([GG])` of admissible `(𝔤, K_∞)`-modules of forms

Lean module: `Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalClosure`.

Let `D : CentralSimpleUnitaryData E K A n` be central simple unitary data with Harris signature
charts `C`, and assume `A` is a division algebra (`hD : D.IsDivision`). Write `GG` for the
similitude group scheme `D.rationalGroupScheme` over `ℚ`, `𝒜_1` for the Harris automorphic
forms of trivial positive real character,
`D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1`, and `Φ : 𝒜_1 → L²([GG])`
for the injective map `D.cuspidalL2Map …` of
`Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalL2`.

Let `W ⊆ 𝒜_1` be an admissible `(𝔤_ℂ, K_∞)`-module of forms. This module studies the closure
`Φ(W)‾` of `Φ(W)` in `L²([GG])`. If `W` lies in the preimage of an irreducible summand of the
cuspidal spectrum, the closure is invariant under right translation by the real points
`GG(ℝ)`. If `W` is irreducible, the closure has no closed `GG(ℝ)`-invariant subspaces other
than `0` and itself, and its `K_∞`-finite vectors are exactly `Φ(W)`. Together these
statements make `Φ(W)‾` a topologically irreducible unitary representation of `GG(ℝ)` whose
underlying `(𝔤, K_∞)`-module is `W`. This is the standard passage, going back to
Harish-Chandra, from irreducible `(𝔤, K)`-modules inside the discrete spectrum to irreducible
unitary representations.

## Generic results

The section `Generic` makes no reference to `D`.

* `isAdmissibleGKModule_of_injective_map Φ hΦ hΦκ W S hS hW`: an injective linear map `Φ`
  intertwining representations `κ` and `ρ` of a group `K` carries a `κ`-admissible subspace
  `W` onto a `ρ`-admissible subrepresentation `S = Φ(W)`
  (`Langlands.Archimedean.IsAdmissibleGKModule`).
* `isFiniteVector_apply_of_commute T hT hv`: a linear operator `T` commuting with a
  representation `ρ` carries `ρ`-finite vectors to `ρ`-finite vectors.
* `inner_starProjection_lie_add_eq_zero`: let `P` be the orthogonal projection onto a
  subspace `Wc` of a complex inner product space containing a subspace `M`, and let `L` be an
  operator that is skew-adjoint on a set `S ⊇ M` and preserves `M`. If `x, y ∈ S` and
  `P x, P y ∈ M`, then `⟪P (L x), y⟫ + ⟪P x, L y⟫ = 0`.
* `commute_of_oneParameter_of_components π V hV P K hcov hPK hPc g x hx`: let `π` be a
  representation of a real Lie group `H` by bounded operators on a normed space `E`, and let
  `V ⊆ E` be `π`-invariant. Let `K` be a subgroup meeting every connected component of `H`
  (`hcov`). If an operator `P` commutes on `V` with `π(k)` for `k ∈ K` and with `π(c 1)` for
  every smooth one-parameter subgroup `c` of `H`, then `P (π g x) = π g (P x)` for all
  `g ∈ H` and `x ∈ V`.
* `hasDerivAt_orbit_path π hv c hc hc0`: for a smooth vector `v` of `π` and a smooth path
  `c : ℝ → H` with `c 0 = 1`, the curve `t ↦ π(c t) v` is differentiable at `0` with
  derivative the Lie derivative of `π` at `v` in the direction of the velocity
  `leftPathVelocity c 0`.

## Setting of the section `Closure`

The section uses the same data as the section `Decomposition` of
`Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalDecomposition`:

* `hsmooth`, `rho`, `hrho`, `hN`, `hPD` and `hG` (smoothness, a closed matrix representation,
  the parabolic dynamic statement and connected reductivity);
* a maximal compact subgroup `K₀` of `GG(𝔸)` (`hK₀`) whose archimedean factor
  `K_∞ = K₀.comap ofInfinite` is `D.infiniteRealMaximalCompact C` (`hK₀inf`).

On `𝒜_1` it uses the action `κ = D.cuspidalKAction …` of `K_∞` and the Lie algebra action
`πA = D.automorphicCharacterLieAction` of `𝔤_ℂ = D.complexLieAlgebra`. On `L²([GG])` it uses
right translation `π∞` by the infinite adelic points `GG(ℝ)` and its restriction `ρK` to
`K_∞` (`Langlands.Archimedean.normCompactRepresentation`).

## Results of the section `Closure`

* `cuspidalMapSubrepresentation W hWK`: for a `κ`-stable subspace `W`, the image `Φ(W)` as a
  subrepresentation of `ρK`.
* `isContinuousRepresentation_infinite`: `π∞` is a continuous representation.
* `isAdmissibleGKModule_cuspidalMapSubrepresentation W hWK hWadm`: if `W` is `κ`-admissible,
  then `Φ(W)` is an admissible `K_∞`-representation.
* `mem_map_of_mem_closure_of_isFiniteVector W hWK hWadm hv hfin` (**closure recovery**): if
  `W` is `κ`-stable and `κ`-admissible, every `K_∞`-finite vector of `Φ(W)‾` lies in `Φ(W)`.
* `lieDerivative_mem_map_cuspidalL2Map W hWX`: if `W` is stable under `πA`, then `Φ(W)` is
  stable under the Lie derivatives `lieDerivative 𝓘(ℝ, smoothModel ℚ d) π∞ X` for all `X` in
  the model space of the Lie algebra of `GG(ℝ)`.
* `cuspidalL2Map_closure_invariant V hV W hWV hWK hWX hWadm g hw` (**invariance**): let `V`
  be an irreducible closed invariant subspace of `L²([GG])`
  (`Langlands.Analysis.IsIrreducibleSubrepresentation`), and let `W ≤ Φ⁻¹(V)` be stable under
  `κ` and `πA` and `κ`-admissible. Then `w ∈ Φ(W)‾` implies `π∞ g w ∈ Φ(W)‾` for every
  `g ∈ GG(ℝ)`.
* `cuspidalL2Map_lie_mem_of_invariant Z hZc hZinv x φ hφ`: if `Z` is a closed
  `π∞`-invariant subspace containing `Φ φ`, then `Φ(πA x φ) ∈ Z` for every `x ∈ 𝔤_ℂ`.
* `cuspidalL2Map_closure_irreducible W hW hWadm Z hZc hZle hZinv` (**irreducibility**): let
  `W` be an irreducible (`Automorphic.PlaceComponent.IsIrreducible κ πA W`) and `κ`-admissible
  module of forms. Every closed `π∞`-invariant subspace `Z ≤ Φ(W)‾` is `0` or `Φ(W)‾`.
* `hasDerivAt_pointsExpPath_cuspidalL2Map X φ`: for `X` in the real Lie algebra
  `D.realLieAlgebra`, the curve `t ↦ π∞(D.pointsExpPath C X t) (Φ φ)` is differentiable at
  `0` with derivative `Φ(πA (1 ⊗ X) φ)`.

## Proof

*Generic lemmas.* For `isAdmissibleGKModule_of_injective_map`, composition with `Φ⁻¹ : Φ(W) ≃ W`
maps the intertwiners from a matrix representation into `Φ(W)` injectively into those into `W`,
which form a finite-dimensional space. For `isFiniteVector_apply_of_commute`, the orbit span of
`T v` lies in the image under `T` of the orbit span of `v`. The inner product identity combines
the self-adjointness of `P`, the skew-adjointness of `L` and `P u = u` for `u ∈ Wc` in a linear
combination of six equations. For `commute_of_oneParameter_of_components`, the elements `g` such
that `P` commutes with `π g` on `V` form a subgroup (by the invariance of `V`). It contains the
images of all smooth one-parameter subgroups, hence the identity component by
`Langlands.Geometry.Manifold.OneParameterSubgroupGenerationProof`. By `hcov` every element is
a product `k · g₀` with `k ∈ K` and `g₀` in the identity component. For
`hasDerivAt_orbit_path`, the chain rule for manifold derivatives (`mvfderiv_comp`) is applied
to the orbit map `g ↦ π g v` and the path `c`, as in
`Langlands.Geometry.Manifold.hasDerivAt_comp_path`.

*Closure recovery.* `Φ(W)` consists of `K_∞`-finite vectors (`cuspidalL2Map_mem_finite`) and is
admissible. `K_∞` is compact, and `π∞` is continuous because it acts by isometries with
continuous orbits. The Library theorem `Langlands.Archimedean.admissibleCompactFiniteClosure`
(the `K`-finite vectors of the closure of an admissible `K`-stable space of `K`-finite vectors
are the space itself) gives the claim.

*Invariance.* Let `P` be the orthogonal projection onto `Φ(W)‾`. Unitarity of right
translation makes `P` commute with `π∞(k)` for `k ∈ K_∞`, since `Φ(W)‾` is `K_∞`-stable. By
closure recovery, `P` sends `K_∞`-finite vectors of `V` into `Φ(W)`. Vectors of `V` that are
finite for the maximal compact subgroup `K₀` are smooth
(`adelicL2FiniteVectorSmoothness`). The Lie derivatives are skew-adjoint on smooth vectors
(`SmoothFunctionalOrbit.inner_lieDerivative_eq_neg`) and preserve `Φ(W)`
(`lieDerivative_mem_map_cuspidalL2Map`, from `lieDerivative_cuspidalL2Map`). The generic
inner-product identity then gives the weak relation
`⟪P (X x), y⟫ + ⟪P x, X y⟫ = 0` for `K₀`-finite `x, y ∈ V`. The Library theorem
`adelicL2BoundedInfinitesimalIntertwining` upgrades it to `P` commuting with every smooth
one-parameter subgroup on `V`. `K_∞` meets every connected component of `GG(ℝ)`
(`infiniteAdelicCompactComponentCoverage`), so `commute_of_oneParameter_of_components` shows
that `P` commutes with all of `π∞` on `V`. For `w ∈ Φ(W)‾ ⊆ V`, this gives
`π∞ g w = π∞ g (P w) = P (π∞ g w) ∈ Φ(W)‾`.

*Lie stability of invariant subspaces.* `Φ φ` is a smooth vector
(`cuspidalL2Map_mem_smoothVectors`), and Lie derivatives of smooth vectors of a closed invariant
subspace stay in it (`Langlands.Archimedean.lieDerivative_mem_of_invariant`). By
`lieDerivative_cuspidalL2Map` these derivatives are `Φ(πA (1 ⊗ X) φ)`; the general element of
`𝔤_ℂ = ℂ ⊗_ℝ 𝔤` is handled by induction on tensors.

*Irreducibility.* `N = W ∩ Φ⁻¹(Z)` is stable under `κ` (by `cuspidalL2Map_cuspidalKAction`)
and under `πA` (by the previous result), so `N = 0` or `N = W`. If `N = W`, then `Φ(W) ⊆ Z`
and `Z = Φ(W)‾` since `Z` is closed. If `N = 0`, let `Q` be the orthogonal projection onto
`Z`. It commutes with `π∞` (`starProjection_commutes_of_invariant`), so `Q (Φ φ)` is a
`K_∞`-finite vector of `Z ⊆ Φ(W)‾`. Closure recovery writes it as `Φ ψ` with `ψ ∈ W`, and then
`ψ ∈ N = 0`. Hence `Q` vanishes on `Φ(W)`, and so on its closure. Since `Q z = z` for `z ∈ Z`,
this gives `Z = 0`.

*Derivatives along one-parameter subgroups.* Apply `hasDerivAt_orbit_path` to the smooth path
`D.pointsExpPath C X` (`contMDiff_pointsExpPath`, `pointsExpPath_zero`) and identify the Lie
derivative in the direction of its velocity with `Φ(πA (1 ⊗ X) φ)` by
`lieDerivative_cuspidalL2Map` and `complexAdelicLieEquiv_tmul`.
