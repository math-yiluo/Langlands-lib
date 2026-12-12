# Summability and square integrals for kernel expansions

The following lemmas in `Langlands.Analysis.OperatorIdeals` supply the integral
identities and convergence estimate used by `ContinuousOperatorKernelTrace`.

* `KernelDiagonal.ae_summable_norm_of_summable_integral_norm` gives almost
  everywhere absolute summability for a countable family of integrable
  functions whose integrals of norms are summable. Tonelli's theorem makes
  the sum of the pointwise norms finite almost everywhere.
* `integral_sq_norm_L2` identifies the
  integral of the squared pointwise norm with the squared `L²` norm for
  functions valued in a complex inner product space. It takes the real part
  of the `L²` inner product of the function with itself.
* `integral_square_eq_tsum_of_expansion` tests the rank-one
  expansion of an operator with square-integrable scalar kernel `K` on a
  σ-finite measure space against the indicator of a measurable set `A` of
  finite measure. For expansion terms `⟪b i, φ⟫ • a i`, the integral of `K`
  over `A × A` is the sum of `(∫_A a i) conj (∫_A b i)`.

The summability estimate uses `ae_summable_norm` from `TraceClassKernelDiagonalCore`.
The square integral formula uses `integral_square_eq_tsum` from `TraceClassKernelDiagonalProof`.
