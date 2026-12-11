# Vanishing of exponential polynomials on rays

This module proves the one-variable uniqueness statements for exponential polynomials
\(t\mapsto\sum_i q_i(t)e^{c_it}\) in a real variable \(t\), with complex polynomials \(q_i\). It also
provides two tools that reduce a multivariable polynomial to such a one-variable polynomial.

## Finite sums with purely imaginary exponents

- `eq_zero_of_tendsto_imaginaryExpPoly`: let the exponents \(z_i\), indexed by a finite type, be
  pairwise distinct with real part zero. If \(\sum_i p_i(t)e^{z_it}\to0\) as \(t\to+\infty\), then
  every \(p_i\) is zero. The proof is a downward induction on a common degree bound \(d\). When all
  \(p_i\) have degree at most \(d\), `faceRayCoefficientExtraction`
  (module `Langlands.Analysis.FaceRayCoefficientExtraction`) recovers the degree-\(d\)
  coefficient of each \(p_j\) as a limit. Here the function and the remainder both tend to zero,
  so this limit is zero. The degree bound then drops to \(d-1\). At \(d=0\) all coefficients are
  zero.
- `sum_eq_sum_image_filter`: rewrites a finite sum \(\sum_{i\in F}q_i(t)e^{c_it}\) as a sum over
  the distinct exponent values \(v\). The coefficient of \(e^{vt}\) is
  \(\sum_{i\in F,\ c_i=v}q_i\).
- `sum_filter_eq_zero_of_tendsto`: the exponents are now purely imaginary but need not be
  distinct. If the finite sum tends to zero, then for every \(w\in\mathbb C\) the grouped polynomial
  \(\sum_{i\in F,\ c_i=w}q_i\) is zero. Regroup by exponent value, then apply
  `eq_zero_of_tendsto_imaginaryExpPoly` to the distinct values.

## Series that sum to zero on a half-line

`sum_filter_eq_zero_of_hasSum_zero` has these hypotheses:

- the family \(q_i(t)e^{c_it}\), indexed by an arbitrary type, is absolutely summable with sum
  zero for every \(t\ge T\);
- all \(q_i\) have degree at most \(d\);
- every exponent \(c_i\) with \(i\) in a finite set \(F\) is purely imaginary;
- every other index with \(q_i\neq0\) has \(\operatorname{Re}c_i\le-\delta<0\).

Then for every \(w\) the grouped polynomial \(\sum_{i\in F,\ c_i=w}q_i\) is zero. On \(t\ge T\) the
finite part over \(F\) is minus the sum over the remaining indices with \(q_i\neq0\). By
`tendsto_tsum_exponentialPolynomialTail` (module `Langlands.Analysis.FaceExponentialPolynomialTail`),
that remaining sum tends to zero. So the finite part tends to zero, and
`sum_filter_eq_zero_of_tendsto` applies.

## Affine lines and polynomial functions

- `affineLinePolynomial p h x` restricts a multivariable polynomial \(p\in\mathbb C[X_\sigma]\) to
  the affine line \(s\mapsto h+sx\), as the one-variable polynomial
  \(\sum_m p_m\prod_{i}(h_i+x_iX)^{m_i}\).
- `eval_affineLinePolynomial`: evaluating it at \(s\) gives \(p(h+sx)\).
- `natDegree_affineLinePolynomial_le`: its degree is at most the total degree of \(p\).
- `affineLinePolynomial_zero`: it is zero when \(p=0\).
- `exists_mvPolynomial_eval_mem_polynomialFunctions`: let \(\ell_i\) be finitely or infinitely
  many real-linear forms on a real vector space \(V\). Then \(v\mapsto p(\ell_i(v))_i\) lies in
  `Langlands.Global.polynomialFunctions V N` for some \(N\). The proof is induction on \(p\)
  (constants, sums and products with a variable).

## Source

These statements are the one-variable step of the uniqueness of exponential-polynomial
expansions in W. Casselman and D. Miličić, *Asymptotic behavior of matrix coefficients of
admissible representations*, Duke Math. J. 49 (1982), Lemma A.1.7, printed p. 924, proof
printed pp. 925–927. The Lean proofs above follow their own route: degree extraction by finite
sampling, and the tail bound from the modules named above.
