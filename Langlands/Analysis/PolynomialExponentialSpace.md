# Finite-dimensional spaces of polynomial exponential functions

Module `Langlands.Analysis.PolynomialExponentialSpace`, namespace `Langlands.Analysis`.

Lapid 2011 (*On Arthur's asymptotic inner product formula of truncated Eisenstein series*, §4, p.316)
measures polynomial exponential functions by the classes `PE_{≤ l}(A)` (`IsPolyExpWithin A l`): sums
`∑_k P_k e^{λ_k}` with `λ_k ∈ A` and `∑_k (deg P_k + 1) ≤ l`. These classes are not closed under
addition, so they are not linear subspaces. This module introduces linear spaces containing them, so
that the Library lemma `InductionStages.integral_mem` applies. That lemma says that a pointwise
integral of a family of functions in a finite-dimensional space of functions lies in that space.

Let `V` be a real vector space, `ℓ_i : V → ℂ` (`i ∈ ι`, `ι` finite) real-linear forms and `d` a degree
bound.

* `polyExpCombination ℓ d`: the complex-linear map `(P_i)_i ↦ ∑_i P_i e^{ℓ_i}` on families of polynomial
  functions of degree at most `d` (`Langlands.Global.polynomialFunctions V d`).
* `polyExpSpace ℓ d`: its range, the functions `∑_i P_i e^{ℓ_i}` with `deg P_i ≤ d`.
* `finiteDimensional_polyExpSpace`: if `V` is finite-dimensional, so is `polyExpSpace ℓ d`, because each
  space of polynomial functions of bounded degree is (Library `finiteDimensional_polynomialFunctions`).
* `isPolyExpWithin_of_mem_polyExpSpace`: a function of `polyExpSpace ℓ d` lies in
  `PE_{≤ |ι|(d + 1)}` with exponents among the `ℓ_i`. The index set is enumerated by
  `Fintype.equivFin`.
* `mem_polyExpSpace_of_isPolyExpWithin`: conversely, a function in `PE_{≤ l}(A)` lies in
  `polyExpSpace ℓ d` if every exponent of `A` is one of the `ℓ_i` and `l ≤ d + 1`. Each polynomial
  `P_k` of the presentation has degree at most `l − 1 ≤ d`. Each term `P_k e^{λ_k}` is the image of the
  family with `P_k` at an index `i` with `ℓ_i = λ_k` and zero elsewhere, and the space is closed under
  sums.
