# Evaluations spanning the dual of a space of polynomial functions

Module `Langlands.Analysis.PolynomialEvaluationSpanning`, namespace `Langlands.Analysis`.

The module records an elementary interpolation principle. It is used to pass from a property of
the values of a polynomial family at almost all points of an open set to the same property at all
points, and to express the coefficients of a polynomial through its values at finitely many fixed
points. These auxiliary results use the linear-algebra and integration lemmas named below. In the
application to Lapid's regularized integrals (*On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, 2011, printed pp. 318–321), they extend the convergence of the Levi
pairing from almost every split-component coordinate to every coordinate and show that its
polynomial factor has bounded degree.

`polynomialFunctions E d` is the Library's space of complex polynomial functions of degree at
most `d` on a real vector space `E` (`Langlands.Global.polynomialFunctions`): the complex span of
the products of at most `d` real linear forms.

## Results

* `exists_finsupp_eval_of_separating`. Let `Pol` be a finite-dimensional space of complex
  functions on a set `V`, and `S ⊆ V` a set such that the only element of `Pol` vanishing on `S`
  is `0`. Then for every linear functional `L` on `Pol` there are finitely many points
  `s ∈ S` and coefficients `c_s` with `L(p) = ∑_s c_s p(s)` for all `p ∈ Pol`.
  Proof: the evaluations `ev_s`, `s ∈ S`, have common kernel `0` in `Pol`, which is contained in
  the kernel of `L`; Mathlib's `FiniteDimensional.mem_span_of_iInf_ker_le_ker` then puts `L` in
  the span of the `ev_s`.

* `exists_mem_eq_integral_on`. Let `U` be a finite-dimensional space of complex functions on `V`,
  `C ⊆ V`, `m` a measure on a measurable space `Y`, and `w_y ∈ U` (`y ∈ Y`) a family such that
  `y ↦ w_y(v)` is integrable for every `v ∈ C`. Then there is `q ∈ U` with
  `∫ w_y(v) dm(y) = q(v)` for all `v ∈ C`. Proof: the restrictions to `C` of the elements of `U`
  form a finite-dimensional space of functions on `C`, and the Library lemma
  `Langlands.Archimedean.InductionStages.integral_mem` (a pointwise integral of a family in a
  finite-dimensional space of functions stays in that space) applies to the restricted family.

For a finite-dimensional real normed space `E`:

* `analyticOnNhd_of_mem_polynomialFunctions`, `continuous_of_mem_polynomialFunctions`: polynomial
  functions are real analytic, hence continuous (induction on the span; a product of continuous
  linear forms is analytic).
* `eq_zero_of_mem_polynomialFunctions_of_subset_closure`: a polynomial function that vanishes on a
  set `S` whose closure contains a nonempty open set `U` is zero. By continuity it vanishes on
  `U`, and by the identity theorem for analytic functions on the connected space `E`
  (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`) it vanishes everywhere.
* `exists_finsupp_eval_polynomialFunctions`: hence, for such `S`, every linear functional on
  `polynomialFunctions E d` is a finite linear combination of evaluations at points of `S`
  (the space is finite-dimensional by the Library theorem
  `finiteDimensional_polynomialFunctions`).
* `subset_closure_of_measure_diff_eq_zero`: if `μ` is a measure that is positive on nonempty open
  sets, `U` is open and `μ(U ∖ S) = 0`, then `U ⊆ closure S`. Otherwise a nonempty open subset of
  `U` would miss `S` and have measure zero.

## Integrals of a polynomial family

* `integrable_and_integral_of_polynomial_family`. Let `vol` be a measure on `E` that is positive
  on nonempty open sets, `m` a measure on a measurable space `Y`, and `G : E → Y → ℂ` a function
  with `G(x, y) = e^{ε(x)} P_y(x)`, where `ε : E → ℂ` is any function and `P_y` is a polynomial
  function of degree at most `d` for every `y`. If `y ↦ G(x, y)` is integrable for `vol`-almost
  every `x` in a nonempty open set `U`, then it is integrable for every `x`, and there is a
  polynomial function `P̄` of degree at most `d` with `∫ G(x, y) dm(y) = e^{ε(x)} P̄(x)` for all
  `x`.
  Proof: the set `S` of points `x` where `G(x, ·)` is integrable has full measure in `U`, so its
  closure contains `U` (`subset_closure_of_measure_diff_eq_zero`). For `x₀ ∈ E` the evaluation at
  `x₀` on polynomial functions is a finite combination `p(x₀) = ∑_s c_s p(s)` of evaluations at
  points `s ∈ S` (`exists_finsupp_eval_polynomialFunctions`); applied to `p = P_y` this writes
  `y ↦ P_y(x₀)` as a finite combination of the integrable functions `y ↦ P_y(s) = e^{−ε(s)} G(s, y)`.
  The function `P̄(x) = ∫ P_y(x) dm(y)` is a polynomial function of degree at most `d` by the
  Library lemma `Langlands.Archimedean.InductionStages.integral_mem`: a pointwise integral of a
  family in a finite-dimensional space of functions stays in that space.
