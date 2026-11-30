# Pointwise limits of polynomial exponential functions

Module `Langlands.Analysis.PolynomialExponentialLimitStatement`, namespace `Langlands.Analysis`.
It imports `Langlands.Global.AdelicExponentPolynomialIntegral`, which provides (through
`Langlands.Global.AdelicLeadingCuspidalComponents`) `Langlands.Global.polynomialFunctions V n`,
the complex span of the products of at most `n` real-linear forms on a real vector space `V`, and
the theorem `Langlands.Global.polynomialFunctions_comp_linear` that composing with a linear map
preserves this space. It also imports Mathlib's finite-dimensional normed spaces and the complex
exponential.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
Certain L-Functions, Clay Math. Proc. 13 (2011), §4, printed pp. 315–316 (PDF pp. 324–325 of the
volume). Section 4 begins at the foot of printed p. 314 with the definition of a polynomial
exponential function; the multiset `E(f)` is defined on p. 315, and the class `PE^V_{≤ l}(A)` and
Lemma 1 are on p. 316.

Let `V` be a real vector space of dimension `d` and `V^*_ℂ` its complexified dual. A polynomial
exponential function on `V` is `f(v) = ∑_i P_i(v) e^{⟨λ_i, v⟩}` with `P_i ∈ ℂ[V]` and
`λ_i ∈ V^*_ℂ`. The decomposition is unique when the `λ_i` are distinct and every `P_i ≠ 0`. For
this decomposition Lapid writes `E(f)` for the multiset of exponents, in which `λ_i` appears
`deg P_i + 1` times. For `A ⊆ V^*_ℂ` and an integer `l ≥ 1`, `PE^V_{≤ l}(A)` is the set of
polynomial exponential functions whose exponent multiset has at most `l` elements, all in `A`.

**Lemma 1.** Suppose that `A ⊆ V^*_ℂ` is compact and `l ≥ 1` is an integer. Let `f_n` be a
sequence in `PE^V_{≤ l}(A)` and `U` a non-empty open subset of `V` such that the limit
`f(v) := lim_n f_n(v)` exists for `v ∈ U`. Then the limit exists for all `v ∈ V` and
`f ∈ PE^V_{≤ l}(A)`.

Lapid's proof treats `V = ℝ` with his extrapolation formula (7), which writes a function in
`PE_ℝ({λ_1, …, λ_m})` through its values at `m` equally spaced points with coefficients that are
continuous in the exponents. For general `V` he restricts to lines and uses the difference
equations (5).

## Contents

- `IsPolyExpWithin A l f`, for `A : Set (V →ₗ[ℝ] ℂ)` on a real vector space `V` with no topology
  and no finiteness condition on its dimension: there are `m`, exponents `λ_k ∈ A` (`k < m`),
  degrees `d_k` and polynomial functions `P_k ∈ polynomialFunctions V (d_k)` with
  `∑_k (d_k + 1) ≤ l` and `f(v) = ∑_k P_k(v) e^{λ_k(v)}` for every `v`. On a finite-dimensional
  `V` this is Lapid's `PE^V_{≤ l}(A)`; see the correspondence below. The function `0` is in the
  class for every `l`, through `m = 0`.
- `IsPolyExpWithin.mono_exponents`: if `A ⊆ B`, then `IsPolyExpWithin A l f` implies
  `IsPolyExpWithin B l f`. The same presentation works.
- `IsPolyExpWithin.comp_linear`: for a real-linear map `L : W →ₗ[ℝ] V`, `IsPolyExpWithin A l f`
  implies `IsPolyExpWithin ((fun λ => λ.comp L) '' A) l (f ∘ L)`. The presentation
  `f = ∑_k P_k e^{λ_k}` pulls back to `f ∘ L = ∑_k (P_k ∘ L) e^{λ_k ∘ L}`, with the same degrees
  by `polynomialFunctions_comp_linear`.
- `PolynomialExponentialLimitStatement` (**Lemma 1**): for every finite-dimensional real normed
  space `E` (in `Type`) and every `A : Set (E →ₗ[ℝ] ℂ)` whose image under
  `LinearMap.toContinuousLinearMap` is compact in `E →L[ℝ] ℂ`, every `l`, and every sequence
  `f : ℕ → E → ℂ` with `IsPolyExpWithin A l (f n)` for all `n`, the following holds. Let `U ⊆ E`
  be open and nonempty, and let `g : E → ℂ` satisfy `f n v → g v` for every `v ∈ U`. Then there
  is `G : E → ℂ` with `IsPolyExpWithin A l G`, with `f n v → G v` for every `v ∈ E`, and with
  `g v = G v` for `v ∈ U`.

## Correspondence with the source

**Exponents.** For a finite-dimensional real vector space `V`, the complexified dual
`V^*_ℂ = V^* ⊗_ℝ ℂ` is the space `V →ₗ[ℝ] ℂ` of real-linear maps `V → ℂ`, and `⟨λ, v⟩` is the
value `λ v`. So the exponents of `IsPolyExpWithin` are the elements of `V^*_ℂ`, and `A` is a
subset of `V^*_ℂ`.

**Polynomials.** On a finite-dimensional `V`, the complex polynomial functions of degree at most
`d` are exactly the elements of `polynomialFunctions V d`. In coordinates with respect to a basis,
such a polynomial is a complex combination of monomials of total degree at most `d` in the
coordinate functions, each a product of at most `d` real-linear forms; conversely a product of at
most `d` real-linear forms is a polynomial of degree at most `d`, and so is a complex combination
of such products.

**Presentations.** The presentation in `IsPolyExpWithin` may repeat an exponent and may have zero
polynomials, and `d_k` is only an upper bound for the degree of `P_k`. This does not change the
class. Given such a presentation, group the terms with equal exponents: for each exponent `λ` the
sum of the `P_k` with `λ_k = λ` has degree at most the largest of these `d_k`. Discarding the
exponents whose grouped polynomial is `0` gives the decomposition with distinct exponents and
nonzero polynomials, which by uniqueness is the one defining `E(f)`. Each exponent `λ` then
appears in `E(f)` at most `max d_k + 1 ≤ ∑_{λ_k = λ} (d_k + 1)` times, so `E(f)` has at most
`∑_k (d_k + 1) ≤ l` elements, all in `A`. Conversely, Lapid's decomposition of
`f ∈ PE^V_{≤ l}(A)`, with `d_i = deg P_i`, is a presentation as in `IsPolyExpWithin`.

**The case `l = 0`.** Lapid requires `l ≥ 1`. The definition and the statement allow `l = 0`; then
`∑_k (d_k + 1) ≤ 0` forces `m = 0`, so the class contains only the function `0`, and Lemma 1 for
`l = 0` holds trivially with `G = 0`.

**The space.** The space `V` of the lemma is a finite-dimensional real normed space `E`. On a
finite-dimensional real vector space all Hausdorff vector space topologies coincide, so openness
of `U` does not depend on the norm. The linear equivalence `LinearMap.toContinuousLinearMap`
identifies `E →ₗ[ℝ] ℂ` with the finite-dimensional space `E →L[ℝ] ℂ`, and compactness of `A`
refers to its topology, which is the topology of `V^*_ℂ`. The statement quantifies over
`E : Type`. Every finite-dimensional real vector space is linearly isomorphic to some
`Fin k → ℝ`, and composing with a linear isomorphism preserves the class
(`IsPolyExpWithin.comp_linear`, applied to the isomorphism and to its inverse). In particular the
statement applies, through linear coordinates, to a finite-dimensional real vector space without a
topology, such as the real cocharacter space `Langlands.GroupScheme.RealTorusSpace.V T` of a torus,
where Lapid's truncation parameter lives.

**The conclusions.** The two conclusions of Lemma 1 are both stated: the limit exists at every
point of `E`, and the limit function belongs to `PE_{≤ l}(A)`. The limit function is `G`; it
agrees on `U` with the given `g`, which is arbitrary outside `U`.

This module states the lemma and does not prove it. The two theorems above are elementary
properties of the class, proved here.
