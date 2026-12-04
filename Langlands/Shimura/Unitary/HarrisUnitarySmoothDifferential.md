# The differential of right translation on smooth functions of the norm-one quotient

Let `G¹ = HarrisUnitaryGroup n I d` be the norm-one group, `Kc = harrisUnitaryCompact n I d`
its compact subgroup and `𝔤¹ = HarrisUnitaryLieAlgebra n I` its complexified Lie algebra. Let
`Δ` be a subgroup of `G¹` whose left quotient `Q = Δ \ G¹` is compact. On the space `S∞` of
exponential-chart smooth functions on `Q` (`harrisUnitarySmoothQuotient`), let `π` be a Lie
algebra action satisfying `IsHarrisUnitarySmoothQuotientDifferential`: for every tangent curve
`γ` with tangent vector `X` and every point `q`, the derivative of `t ↦ f(q γ(t))` at `0`
is `(π X f)(q)`. Let `L` be a square-integrable realization (`HarrisUnitaryQuotientL2`): a
finite measure on `Q`, a unitary right regular representation on `L²(Q)` and an injective,
equivariant embedding of `S∞` into `L²(Q)`.

The module proves the analytic facts that turn a closed invariant subspace `H` of `L²(Q)` into
the compact-finite smooth `(𝔤, K)`-module of the Matsushima decomposition. For a unitary
representation, the compact-finite smooth vectors form a `(𝔤, K)`-module
(Knapp–Vogan, *Cohomological induction and unitary representations*, 1995, Introduction §1,
printed p. 5). Its Hermitian form is invariant in the sense of (0.5) on printed p. 6, so
the real form acts by skew-Hermitian operators. The `(𝔤, K)`-modules attached to the spectral
summands of `L²(Γ \ G)` are those of Borel–Wallach, *Continuous cohomology, discrete
subgroups, and representations of reductive groups* (2nd ed., 2000), VII.5.1–5.2, printed
pp. 147–148. Here these facts are proved directly for the pointwise model `S∞` and the action
`π`. The argument differentiates along one-parameter subgroups, using the compactness of `Q`.
No Fréchet topology on `S∞` is used. The proofs only need `0 < n`, so that the real form spans
`𝔤¹`, and compactness of `Q`. Discreteness of `Δ` is not used.

## One-parameter subgroups

- `harrisUnitaryRealForm_mem_lieModel`: a vector `X` of the real form
  (`harrisUnitaryRealForm`) lies in the real exponential Lie model `HarrisUnitaryLieModel`.
- `harrisUnitaryRealCurve X hX t = exp(t X)` is the one-parameter subgroup through `X`.
  `isHarrisUnitaryTangent_realCurve` shows it is a tangent curve with tangent vector `X`,
  `harrisUnitaryRealCurve_add` gives `exp((s + t) X) = exp(s X) exp(t X)`, and
  `harrisUnitaryRealCurve_zero` and `continuous_harrisUnitaryRealCurve` give its value at `0`
  and its continuity.
- `IsHarrisUnitaryTangent.conj`: if `γ` has tangent vector `X`, then `t ↦ g γ(t) g⁻¹` has
  tangent vector `Ad(g) X` (`HarrisUnitaryGroup.adjoint`). The proof differentiates the matrix
  product entrywise.

## Uniform difference quotients

- `hasDerivAt_rightTranslate_realCurve`: by the one-parameter law, the derivative of
  `t ↦ f(q exp(t X))` at every time `s` is `(π X f)(q exp(s X))`.
- `norm_sub_le_of_hasDerivAt_uIcc` is the mean value bound `‖φ(t) − φ(0)‖ ≤ ε |t|` for a
  function `ℝ → ℂ` whose derivative is bounded by `ε` on the interval between `0` and `t`.
- `continuous_rightTranslate_realCurve` and `exists_forall_norm_rightTranslate_sub_lt`: a
  continuous function `g` on the compact quotient satisfies `|g(q exp(sX)) − g(q)| < ε` for
  all `q` once `|s|` is small. The proof applies the tube lemma to the jointly continuous map
  `(s, q) ↦ g(q exp(sX))`.
- `eventually_norm_rightTranslate_sub_le`: for `f ∈ S∞` and small `t`, uniformly in `q`,
  `|f(q exp(tX)) − f(q) − t (π X f)(q)| ≤ ε |t|`. Apply the mean value bound to
  `s ↦ f(q exp(sX)) − s (π X f)(q)`, whose derivative `(π X f)(q exp(sX)) − (π X f)(q)` is
  uniformly small. The function `π X f` is continuous because exponential-chart smooth
  functions are continuous; a private lemma of the module proves this from the translated
  exponential charts.

## The derivative in the square mean

- `HarrisUnitaryQuotientL2.norm_smoothEmbedding_le`: a uniform bound `C` on a smooth function
  bounds the `L²` norm of its class by `μ(Q)^{1/2} C`.
- `tendsto_rightAction_slope`: for `X` in the real form, the difference quotients
  `t⁻¹ (R(exp tX) f − f)` of the classes of smooth functions converge in `L²(Q)` to the class of
  `π X f` as `t → 0`. This follows from the uniform estimate and the finiteness of the
  measure.

## Consequences in `L²`

- `span_harrisUnitaryRealForm` and `harrisUnitaryRealForm_induction`: for `0 < n` the real
  form spans `𝔤¹` over `ℂ`. So a property that holds on the real form and is preserved by
  `0`, sums and complex multiples holds for all of `𝔤¹`. All statements below are proved on
  the real form and extended this way.
- `smoothEmbedding_lie_mem`: let `H` be a closed subspace of `L²(Q)` invariant under right
  translation. If the class of `f` lies in `H`, so does the class of `π X f`. On the real
  form this holds because `H` contains the difference quotients and is closed.
- `lie_apply_comm_of_smoothEmbedding`: let `T` be a continuous operator on `L²(Q)` commuting
  with right translation, and `p : S∞ → S∞` a linear map with class of `p f` equal to `T`
  applied to the class of `f`. Then `π X (p f) = p (π X f)`. On the real form both sides are
  limits of the same difference quotients, and the embedding is injective. This applies, for
  instance, to the orthogonal projection onto a closed invariant subspace when it maps smooth
  functions to smooth functions.
- `inner_smoothEmbedding_lie_add`: for `X` in the real form,
  `⟨π X f, h⟩ + ⟨f, π X h⟩ = 0` for the `L²` inner product of the classes. Differentiate the
  identity `⟨R(exp tX) f, R(exp tX) h⟩ = ⟨f, h⟩` at `t = 0`. This is the skewness in
  Knapp–Vogan (0.5).

## Covariance and compact-finite vectors

- `smoothRightAction_lie`: `R(g) π(X) = π(Ad(g) X) R(g)` on `S∞`. On the real form both sides
  at `q` are the derivative of `t ↦ f(q g exp(tX))`. The curve `t ↦ g exp(tX) g⁻¹` has
  tangent vector `Ad(g) X` (`IsHarrisUnitaryTangent.conj`), and derivatives are unique.
- `FiniteVectors.IsFiniteVector.apply_of_covariant` is a general statement. Let `φ` be a
  linear action of a finite-dimensional space `𝔤` on `V` with
  `ρ(k) φ(X) = φ(ad(k) X) ρ(k)`. Then `φ(X)` maps `ρ`-finite vectors to finite vectors.
  The orbit of `φ(X) v` lies in the span of the vectors `φ(Y) u` with `u` in the orbit span of
  `v`, which is finite-dimensional.
- `isFiniteVector_lie`: hence `π X` preserves the compact-finite smooth functions. The module
  also records the instance `Module.Finite ℂ (HarrisUnitaryLieAlgebra n I)`.

## Restriction to stable subspaces

Let `V ≤ S∞` be stable under the compact action `R∞` (`harrisUnitarySmoothCompactAction`) and
under every `π X`. The Lie action restricted to `V` is the Library's `BGChase.restrictLie`.

- `harrisUnitaryRestrictCompact V hK` is the restriction of `R∞` to `V`, with values given by
  `harrisUnitaryRestrictCompact_apply`.
- `continuous_rightTranslate_apply` (right translation of a fixed point is continuous in the
  group element) and `exists_finsupp_apply_eq_sum` are auxiliary. The second says: on a
  finite-dimensional subspace, every linear functional is a finite linear combination of the
  coordinates of an injective linear map into functions. Here the coordinates are the point
  evaluations of smooth functions.
- `harrisUnitaryStabilizerPair_isGKModule_restrict`: if all vectors of `V` are
  compact-finite, then `V` is a `(𝔤, K)`-module for `harrisUnitaryStabilizerPair`
  (`HarishChandraPair.IsGKModule`). The vectors are finite because `V` embeds in `S∞`. For the
  continuity and derivative conditions, a linear functional on the finite-dimensional span of
  an orbit and of `π X v` is a finite combination of point evaluations. Each point evaluation
  is continuous along `Kc` and differentiable along tangent curves, with derivative given by
  `IsHarrisUnitarySmoothQuotientDifferential`. Covariance is `smoothRightAction_lie`.
- `harrisUnitaryRestrictForm V L hK` is the `L²` inner product on `V` as a positive definite
  invariant Hermitian form (`InvariantPositiveForm`). It is definite because the embedding is
  injective and invariant because the right regular representation is unitary.
  `harrisUnitaryRestrictForm_inner` gives its values.
- `harrisUnitaryStabilizerPair_isUnitarizable_restrict`: with this form, `V` is unitarizable
  (`HarishChandraPair.IsUnitarizable`). Skewness on the real form is
  `inner_smoothEmbedding_lie_add`.

## Compact-finite smooth constituents

- `harrisUnitaryConstituent L H` is the subspace of compact-finite smooth functions whose class
  lies in `H`, that is `H.comap L.smoothEmbedding ⊓ (FiniteVectors.subrepresentation R∞)`.
  This is the expression required for the field `space` of `HarrisUnitaryMatsushimaSummand`.
  `mem_harrisUnitaryConstituent` unfolds membership.
- `harrisUnitaryConstituent_compact`: when `H` is invariant, the constituent is stable under
  `R∞`. `harrisUnitaryConstituent_lie`: when `H` is also closed, it is stable under every
  `π X` (`smoothEmbedding_lie_mem` and `isFiniteVector_lie`).
- `harrisUnitaryConstituent_isGKModule`: the constituent of a closed invariant subspace, with
  the restricted actions, is a unitarizable `(𝔤, K)`-module.
- `HarrisUnitaryMatsushimaSummand.ofHilbert` builds a `HarrisUnitaryMatsushimaSummand` from
  three inputs. The first is a closed, invariant, nonzero, topologically irreducible subspace
  `H`. The second and third are irreducibility (`IsIrreducibleGKModule`) and admissibility
  (`IsAdmissibleGKModule`) of its constituent with the restricted actions. Its space is the
  constituent, so the field `space_eq` holds by definition. The `(𝔤, K)`-module and
  unitarizability fields come from `harrisUnitaryConstituent_isGKModule`. This module does not
  prove irreducibility and admissibility of the constituent. They are Harish-Chandra's
  admissibility theorem and the correspondence between closed invariant subspaces and
  submodules of compact-finite smooth vectors (Knapp–Vogan, Theorems 0.3–0.4, printed p. 6).
