# Matrix coefficients as smooth vectors of a right regular representation

Lean module: `Langlands.Representation.RealReductive.RightRegularCoefficientMap`.

## Setting

`G` is a topological group and `Z` a topological group with its Borel σ-algebra and a
right-invariant measure `μ` (locally finite, inner regular on sets of finite measure). Two
continuous homomorphisms `ι : Z →* G` and `φ : G →* Z` with `ι (φ g) = g` are given. In the
intended application `Z = ⁰G = R.zeroGroup` is all of `G`, `ι` is the inclusion and `φ` its
inverse; the module is written for the pair because the group carrying the measure and the group
acting are different types in Lean. `π` is a Hilbert representation of `G` and `x₀ ∈ π` is a fixed
vector.

## Definitions

* `rightRegularAlong μ φ hφ : HilbertRepresentation G` — the representation of `G` on `L²(Z, μ)`
  by right translation through `φ`: `g` acts by `f ↦ f(· φ(g))`, which is
  `Langlands.Analysis.compactRightRegular μ (φ g)` (`rightRegularAlong_action_apply`). Joint
  continuity comes from the strong continuity of right translation on `L²`
  (`continuous_compactRightRegular_apply`) and the fact that right translations preserve the norm
  (`norm_compactRightRegular_apply`): `‖R(z) f − R(z₀) f₀‖ ≤ ‖f − f₀‖ + ‖R(z) f₀ − R(z₀) f₀‖`. It is unitary
  (`isUnitary_rightRegularAlong`).
* `coefficientAlong π ι x₀ u : Z → ℂ` — the matrix coefficient `z ↦ ⟪x₀, π(ι z) u⟫`; it is
  continuous (`continuous_coefficientAlong`), additive and homogeneous in `u`, and
  `coefficientAlong π ι x₀ u (z φ(g)) = coefficientAlong π ι x₀ (π(g) u) z`
  (`coefficientAlong_mul`).
* `coefficientLp μ π ι x₀ u : L²(Z, μ)` — the class of `coefficientAlong π ι x₀ u` when this
  function is square integrable, and `0` otherwise (`coefficientLp_of_memLp`).
* `coefficientLpOn μ π ι x₀ S hS : S →ₗ[ℂ] L²(Z, μ)` — on a subspace `S` all of whose
  coefficients against `x₀` are square integrable, the coefficient map `u ↦ coefficientLp μ π ι x₀ u`
  as a complex linear map (`coefficientLpOn_apply`).

## Results

Assume in addition that `Z` is second countable and `μ` is s-finite, and let
`R : RealReductiveGroup 𝔸 G` be a linear real reductive group structure on `G`.

* `hasLieDerivativeFrechet_rightRegularAlong` and `hasLieDerivativeFrechet_coefficientLp`: if
  `u'` is the derivative of `u` along `X ∈ 𝔤` in `π` (`HasLieDerivativeFrechet`) and the
  coefficients of `u` and `u'` against `x₀` are square integrable, then the class of the
  coefficient of `u'` is the derivative along `X` of the class of the coefficient of `u` in
  `rightRegularAlong μ φ hφ`.
* `iteratedLieDerivativeFrechet_coefficientLp`: for a predicate `P` on `π.Space` preserved by
  the derivatives `dπ(X)`, which exist on vectors satisfying `P`, and whose vectors have square
  integrable coefficients, the iterated derivatives of the class of the coefficient of `v` are the
  classes of the coefficients of the iterated derivatives of `v`.
* `coefficientLp_mem_smoothVectorsFrechet`: under the same hypotheses the class of the
  coefficient of `v` is a smooth vector of `rightRegularAlong μ φ hφ`.
* `coefficientLp_action`: if the coefficient of `u` is square integrable, then
  `coefficientLp μ π ι x₀ (π(g) u) = R(φ g) (coefficientLp μ π ι x₀ u)`, where
  `R = compactRightRegular μ`: the coefficient map intertwines `π` with right translation.
* `coefficientLp_mem_kFiniteVectors`: if `v` is `K`-finite and the span of its `K`-orbit has
  square integrable coefficients, the class of the coefficient of `v` is `K`-finite.
* `coefficientLp_mem_harishChandraSpace`: if `S` is a subspace of `K`-finite vectors, stable
  under `π(k)` for `k ∈ K` and under the derivatives `dπ(X)` (which exist on it), with square
  integrable coefficients, then the class of the coefficient of every `v ∈ S` is a smooth
  `K`-finite vector of `rightRegularAlong μ φ hφ`.

## Proofs

* Derivative. Put `γ(t) = φ(exp tX)`. The derivative hypothesis gives, for every `y ∈ G`, the
  derivative of `s ↦ ⟪x₀, π(y exp sX) u⟫` at `0`, applied through the continuous functional
  `⟪x₀, ·⟫`; `RealReductiveGroup.hasDerivAt_mul_exp_smul` moves it to every `s`, so
  `t ↦ coefficientAlong π ι x₀ u (z γ(t))` has derivative `coefficientAlong π ι x₀ u' (z γ(s))`
  at `s`, for every `z`. `Langlands.Analysis.hasDerivAt_compactRightRegular_oneParameter`
  (module `Langlands.Analysis.RightTranslationLpDerivative`) turns this pointwise statement into
  differentiability of `t ↦ R(γ t) a` in `L²` at `0` with derivative the class of the coefficient
  of `u'`; this is the difference quotient in `HasLieDerivativeFrechet`.
* Iterated derivatives, by induction on the list of directions, using the previous result at
  each step and the uniqueness of derivatives (`HasLieDerivativeFrechet.lieDerivativeFrechet_eq`).
  Smoothness: `smoothVectorsFrechet` asks for the existence of every iterated derivative and the
  continuity of the orbit map, which is `continuous_compactRightRegular_apply` composed with `φ`.
* Intertwining. `coefficientAlong π ι x₀ (π(g) u)` is the right translate of
  `coefficientAlong π ι x₀ u` by `φ(g)` (`coefficientAlong_mul`); right translation preserves `μ`
  (`measurePreserving_mul_right`), so the translate is square integrable and its class is
  `R(φ g)` of the class (`Lp.toLp_compMeasurePreserving`).
* `K`-finiteness. By intertwining, the `K`-orbit of the class of the coefficient of `v` lies in
  the image of the span `W` of the `K`-orbit of `v` under the linear map `coefficientLpOn`; `W` is
  finite dimensional, hence so is the image.

## Source

The construction is the standard embedding of a representation into the regular representation by
matrix coefficients: A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, 2nd ed., Mathematical Surveys and Monographs 67, AMS, 2000,
Chapter IV, Lemma 1.9, printed pp. 77–78, where the coefficients `g ↦ (π(g)v, w)` of `K`-finite
vectors in `L²(⁰G)` realize the representation inside the regular representation of `⁰G`.
