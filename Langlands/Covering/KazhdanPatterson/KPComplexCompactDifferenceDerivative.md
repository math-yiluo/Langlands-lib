# Right derivatives on \(U(n)\) bounded by compact right differences

This module turns a bound on iterated right differences of a function on the unitary group
\(U(n)\) into a bound on iterated right derivatives along skew-Hermitian directions. It is used to
show that a Whittaker functional bounded by finitely many derivative seminorms on \(U(n)\) is a
finite-order Whittaker functional in the sense of the Library's smooth multiplicity one theorem
(`ComplexSmoothWhittakerMultiplicityOne.IsFiniteOrderWhittakerFunctional`), whose continuity
condition is phrased with compact right differences.

Let \(f\) be a smooth function on \(\mathrm{GL}_n(\mathbb C)\) and \(\varphi = f|_{U(n)}\). The
Library's `CompactProfileDifferenceBound J φ R` says that for all \(k_1,\dots,k_j\in U(n)\) with
\(j\le J\) the iterated right difference
\(\Delta_{k_1}\cdots\Delta_{k_j}\varphi\) (`compactFunctionDifference`, with
\(\Delta_k\psi(x)=\psi(xk)-\psi(x)\)) is bounded by \(R\prod_i\|k_i-1\|\) (`displacementProduct`).

- `unitaryExp hX t` is \(\exp(tX)\in U(n)\) for a skew-Hermitian matrix \(X\) (`expCurve`,
  `expCurve_mem_unitaryCompact`); `toUnits_mul_unitaryExp` identifies \(x\exp(tX)\) in
  \(\mathrm{GL}_n(\mathbb C)\).
- `compactFunctionDifference_append_singleton`, `compactFunctionDifference_smul`,
  `displacementProduct_append_singleton`: appending one more step \(k\) applies the difference
  \(\Delta_k\) first; differences are linear; the displacement product gains the factor
  \(\|k-1\|\).
- `tendsto_compactFunctionDifference`: iterated differences commute with pointwise limits.
- `tendsto_norm_slope_expCurve`: \(\|t^{-1}(\exp(tX)-1)\|\to\|X\|\) as \(t\to0\), \(t\neq0\).
- `norm_compactFunctionDifference_iteratedRightDerivative_le`: for skew-Hermitian
  \(X_1,\dots,X_l\) and \(k_1,\dots,k_j\in U(n)\) with \(j+l\le J\), the iterated difference
  \(\Delta_{k_1}\cdots\Delta_{k_j}\) of the restriction of
  \(X_1\cdots X_l f\) (`iteratedRightDerivative ℂ [X₁, …, X_l] f`) to \(U(n)\) is bounded by
  \(R\prod_i\|X_i\|\prod_i\|k_i-1\|\). The proof is by induction on the word. For the word
  \(X::X_s\), the function \(D = X_s f\) is smooth (`contMDiff_iteratedRightDerivative`), and
  \(X D(y)\) is the limit of \(t^{-1}(D(y\exp(tX))-D(y))\) (`hasDerivAt_apply_mul_expCurve`). The
  differences of these quotients are \(t^{-1}\) times differences with the extra step
  \(\exp(tX)\), bounded by induction by
  \(R\prod_{X_s}\|X_i\|\prod_i\|k_i-1\|\,\|t^{-1}(\exp(tX)-1)\|\). Passing to the limit
  \(t\to0\) gives the factor \(\|X\|\).
- `norm_iteratedRightDerivative_le_of_differenceBound`: the case of no differences. If
  `CompactProfileDifferenceBound J (fun x => f (Unitary.toUnits x)) R` holds and \(X_1,\dots,X_l\) are
  skew-Hermitian with \(l\le J\), then
  \(\|X_1\cdots X_l f(x)\|\le R\prod_i\|X_i\|\) for every \(x\in U(n)\).
