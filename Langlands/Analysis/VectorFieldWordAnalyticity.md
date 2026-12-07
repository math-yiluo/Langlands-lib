# Analyticity of solutions of polynomial equations in a sum of squares of vector fields

The module `Langlands.Analysis.VectorFieldWordAnalyticity` works on the Euclidean space
\(F=\mathbb R^d\) (`EuclideanSpace ℝ (Fin d)`). It proves that a smooth function annihilated by a
polynomial in a sum of squares \(\Delta=\sum_i \partial_{V_i}^2\) of analytic, pointwise spanning
vector fields is real analytic.

## Declarations

- `analyticOnNhd_fderiv_apply_field`: if \(f:F\to\mathbb C\) and the vector field \(V\) are
  analytic on a neighbourhood of every point of \(S\), so is \(x\mapsto df_x(V(x))\).
- `analyticOnNhd_vectorFieldWordCoeff`: the coefficients `vectorFieldWordCoeff V w k W` of the
  expansion of a word of directional derivatives (module
  `Langlands.Analysis.VectorFieldWordCoefficients`) are analytic on \(S\) when the vector
  fields are. The proof is by induction on the word, using the recursion of the coefficients.
- `squareWord i`: for \(i:\{0,\dots,j-1\}\to\{0,\dots,N-1\}\), the word
  \([i_0,i_0,i_1,i_1,\dots]\) of length \(2j\) (`length_squareWord`). `prod_map_squareWord` says
  that a commutative monoid product over it is \(\prod_a f(i_a)^2\).
- `sum_mul_self_pow_eq_sum_squareWord`: in a semiring,
  \(\bigl(\sum_a B_aB_a\bigr)^j=\sum_{i}\prod(\text{the word } \mathrm{squareWord}\ i)\), with
  the product taken in the order of the word.
- `analyticOnNhd_of_squareSum_polynomial` (main theorem). Let \(S\subseteq F\) be open and
  let \(V_0,\dots,V_{N-1}\) be vector fields analytic on \(S\). Assume they span at every point:
  no nonzero covector \(\xi\) has \(\xi(V_i(x))=0\) for all \(i\). Let \(G\) assign to each word
  \(w\) a function with \(G(i::w)=\partial_{V_i}G(w)\) on \(S\), where \(G([])\) is smooth on
  \(S\). If for some \(m\) and coefficients \(c_j\) with \(c_m\ne0\)
  \[
    \sum_{j\le m} c_j \sum_{i:\,\mathrm{Fin}\,j\to\mathrm{Fin}\,N} G(\mathrm{squareWord}\ i)=0
    \quad\text{on } S,
  \]
  that is \(\sum_j c_j\Delta^jG([])=0\), then \(G([])\) is real analytic on \(S\).

## Proof of the main theorem

The left side of the equation is a scalar differential operator of order \(2m\) in coordinates,
packaged as a `CoordinateScalarOperator` whose coefficients are the corresponding sums of
`vectorFieldWordCoeff`. They are analytic by `analyticOnNhd_vectorFieldWordCoeff`. The
expansion theorem `vectorFieldWord_expansion` rewrites each \(G(\mathrm{squareWord}\ i)\) in
terms of iterated derivatives of \(G([])\), so the operator applied to \(G([])\) is the given
sum and vanishes on \(S\).

The coefficients of order \(2m\) come only from the words of length \(2m\), that is from
\(j=m\). Words of smaller length have zero top-order coefficients
(`vectorFieldWordCoeff_eq_zero`). The symbol identity `vectorFieldWordCoeff_symbol` then
computes the principal symbol at \((x,\xi)\) as
\[
  c_m\Bigl(\sum_a \xi(V_a(x))^2\Bigr)^m ,
\]
using `prod_map_squareWord` and `Finset.sum_pow'`. By the spanning hypothesis some
\(\xi(V_a(x))\) is nonzero, so the real sum of squares is positive and the symbol does not
vanish: the operator is elliptic on \(S\). The Library's analytic elliptic regularity
theorem `Langlands.Analysis.scalarEllipticAnalyticity` (Morrey–Nirenberg 1957, see
`ScalarEllipticAnalyticityStatement.md`) then gives analyticity of \(G([])\) on \(S\).
