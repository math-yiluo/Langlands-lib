# Averages of representations of compact groups

Module: `Langlands.Analysis.CompactGroupAverage`.

Let `K` be a compact topological group whose σ-algebra is the Borel σ-algebra
(`BorelSpace K`), with a Borel probability measure `μ` (in applications a Haar measure). Let
`σ : K →* (V →L[ℂ] V)` act on a complete Hausdorff locally convex complex space `V`, with
jointly continuous action map `(k, v) ↦ σ k v`. The definition and the linearity of the
averages below hold for any Borel probability measure `μ`; the Borel convention matters,
since it makes continuous scalar integrands measurable. The results on
translation, `K`-finiteness, intertwiners, finite-rank reproduction and closures also assume
`μ` left-invariant, and the approximate identity assumes `μ` positive on nonempty open sets; each
statement below names these hypotheses. This module develops the
averaging operators `w ↦ ∫ c(k) σ(k) w dk` for continuous weights `c`, using the weak
integrals of `Langlands.Analysis.LocallyConvexWeakIntegral`. It proves the two facts about
`K`-finite vectors that underlie Knapp, *Representation Theory of Semisimple Groups*
(1986), Proposition 8.5 (printed p. 208) and the density statement preceding Theorem 8.9
(printed p. 212): admissibility forces `K`-finite vectors of a closure into the subspaces that
contain all averages, and `K`-finite vectors are dense.
The proofs are written for this module. They avoid characters and the Peter–Weyl theorem,
and use Stone–Weierstrass instead.

## Basic notions

- `hasWeakIntegral_comp_mul_left_iff`: left translation of the integrand does not change a
  weak integral against a left-invariant measure.
- `continuous_orbit`: orbit maps `k ↦ σ k w` are continuous.
- `IsOrbitFinite σ v`: the span of the orbit `{σ k v}` is finite-dimensional (`v` is
  `K`-finite).
- `intertwinersOf σ d τ`: for a matrix representation `τ : K →* Matrix (Fin d) (Fin d) ℂ`,
  the complex subspace of linear maps `T : (Fin d → ℂ) → V` with `T (τ k x) = σ k (T x)`.
  It has the same carrier as the intertwiner space in the definition
  `Langlands.RealReductive.IsAdmissibleLC`.
- `matrixCoeffWeight τ hτ i`: the linear map `y ↦ (k ↦ (τ k⁻¹ y)ᵢ)` into `C(K, ℂ)`.
- `hasWeakIntegral_const`: a constant has itself as weak integral against a probability
  measure.

## Left-finite functions

- `IsLeftFinite c`: the left translates `k ↦ c (h⁻¹ k)` of `c : C(K, ℂ)` span a
  finite-dimensional space.
- `IsLeftFinite.mul`, `.add`, `.star` and `isLeftFinite_algebraMap`: products (by
  `Submodule.FG.mul`), sums, complex conjugates and constants of left-finite functions are
  left-finite. `leftFiniteSubalgebra K` is the resulting star subalgebra of `C(K, ℂ)`.
- `exists_isLeftFinite_dist_lt`: if left-finite functions separate the points of the
  compact group `K`, every continuous function is a uniform limit of left-finite ones
  (`ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`).

## Averages

- `compactAverage μ σ c w`: the weak integral `∫ c(k) σ(k) w dμ(k)`.
  `hasWeakIntegral_compactAverage` shows it is a weak integral, since the integrand is
  continuous on a compact space with its Borel σ-algebra and `μ` is a finite Borel
  measure (`hasWeakIntegral_weakIntegral_of_continuous_hasCompactSupport`).
- Linearity in `w` and in `c`: `compactAverage_add`, `compactAverage_smul`,
  `compactAverage_add_left`, `compactAverage_smul_left`. These give `compactAverageWeight`
  (linear in the weight) and `compactAverageCLM` (a continuous linear operator on `V`).
  Continuity comes from `continuous_weakIntegral_of_continuous_uncurry`.
- `compactAverage_mem`: averages of vectors of a closed invariant subspace stay in it.
- `map_compactAverage`: for left-invariant `μ`,
  `σ h (∫ c(k) σ(k) w dk) = ∫ c(h⁻¹ k) σ(k) w dk`.
- `isOrbitFinite_compactAverage`: for left-invariant `μ`, averages against left-finite
  weights are `K`-finite. The orbit of the average lies in the image of the span of the
  translates of `c`.

## Admissibility and closures

All results of this section assume that the probability measure `μ` is left-invariant.

- `averageIntertwiner μ hσ τ hτ i w`: the map `y ↦ ∫ (τ k⁻¹ y)ᵢ σ(k) w dk` intertwines `τ`
  with `σ` (`map_compactAverage`).
- `exists_sum_compactAverage_of_isOrbitFinite`: let `μ` be left-invariant and let `σ` be
  admissible, that is, every `intertwinersOf σ d τ` with `τ` continuous is
  finite-dimensional. Then every `K`-finite
  `v` has the form `v = Σᵢ ∫ cᵢ(k) σ(k) bᵢ dk`, where the `bᵢ` lie in the span `F` of the
  orbit of `v`, and each operator `w ↦ ∫ cᵢ(k) σ(k) w dk` has range in a fixed
  finite-dimensional subspace.
  Proof: take a basis `b` of `F`, the matrix representation `τ k` of `σ k` on `F`
  (continuous, since linear maps out of a finite-dimensional space are continuous), the
  coordinates `a` of `v`, and `cᵢ(k) = (τ k⁻¹ a)ᵢ`. Pointwise
  `Σᵢ cᵢ(k) σ(k) bᵢ = σ(k) σ(k⁻¹) v = v`, and a constant integrates to itself. The average
  against `cᵢ` at `w` is the value at `a` of the intertwiner `averageIntertwiner … i w`.
  So its range lies in the image of the finite-dimensional space `intertwinersOf σ d τ`
  under evaluation at `a`.
- `mem_of_isOrbitFinite_of_mem_closure`: let `μ` be left-invariant, let `σ` be admissible
  and let `x` be `K`-finite.
  Let `S` and `P` be subspaces such that the closure of `S` is invariant and contains `x`,
  and every average of a vector of `S` lies in `P`. Then `x ∈ P`.
  Proof: write `x = Σᵢ Aᵢ bᵢ` as above with `bᵢ` in the closure of `S`. Each `Aᵢ` is
  continuous and maps `S` into `P ⊓ Mᵢ`, which is finite-dimensional and hence closed.

## Density of `K`-finite vectors

- `seminorm_le_integral_of_hasWeakIntegral`: for a continuous real seminorm `p`, a
  continuous `F : K → V`, `c ∈ C(K, ℂ)` and a weak integral `∫ c(k) F(k) dk`,
  `p (∫ c(k) F(k) dk) ≤ ∫ |c(k)| (p (F k) + p (i F k)) dk`.
- `exists_seminorm_compactAverage_sub_lt`: an approximate identity. Let `μ` be positive on
  open sets. For each continuous seminorm `p`, vector `w` and `ε > 0`, some weight `φ`
  satisfies `p (∫ φ(k) σ(k) w dk - w) < ε`. Here `φ` is a normalised Urysohn function
  supported where `σ k w` is close to `w`.
- `mem_closure_isOrbitFinite`: let `μ` be left-invariant and positive on nonempty open sets, and let
  left-finite functions separate the points of `K`. Then every vector of a closed invariant
  subspace `W` is a limit of `K`-finite vectors of `W`.
  Proof: approximate `w` by `∫ φ σ w`, then `φ` uniformly by a left-finite `c`. The error
  is at most `‖c - φ‖ · sup_k (p + p ∘ i)(σ k w)`. The average against `c` is `K`-finite
  and lies in `W`.
