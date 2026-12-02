# Covariant functions on a product of subgroups

Suppose each element of `G` has the form `k n`, with `k ∈ K` and `n ∈ N`. For a
representation `σ` of `K`, `coindProductEquiv` restricts the existing covariant
functions on `G` to `N`. On `N` the coefficient action is the restriction to
`K ∩ N`, expressed by the subgroup comap. The inverse takes the value `σ(k) f(n)`
at `k n`. If `k n = k' n'`, then `k⁻¹ k' = n n'⁻¹` is in the intersection. Its
covariance equation makes the value independent of the factorization.

The equivalence respects right translation by `N`. `coindProductEquiv_translate`
calculates the transported action of every `g ∈ G` by factoring `n g` into its
`K` and `N` components. `continuous_coindProductEquiv_symm` gives the continuity
of the extension when multiplication from `K × N` is a quotient map and the
coefficient action is continuous. The composite with multiplication is the
continuous function `(k, n) ↦ σ(k) f(n)`.

For Clozel's formula (5.16), take the ambient group `S(𝔸) G(ℚ) G₀(𝔸)`, `K` the
product `S(𝔸) G(ℚ)`, `N = G₀(𝔸)`, and `σ` the character given by the scalar
central character and the trivial character on rational points. For `g = s γ x`
and `n ∈ N`, the factorization is `n g = (s γ) (γ⁻¹ n γ x)`. The calculation
therefore gives `χ(s) f(γ⁻¹ n γ x)` under the intersection covariance of
Clozel's construction. The general result here follows from the covariance law
in Mathlib's `Representation.coindV`.

Source for the application: Clozel 1991, (5.15)–(5.16), printed pp. 137–138,
`clozel-1991-selfdual-galois`, SHA-256
`9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
