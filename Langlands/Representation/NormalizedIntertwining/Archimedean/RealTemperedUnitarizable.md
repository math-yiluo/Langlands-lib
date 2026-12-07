# Unitarizability of tempered blocks of \(\mathrm{GL}_n(\mathbb R)\)

`realStandardUnitaryForm` takes the compact Fourier data used by
`RealTemperedForm` in `RealTemperedFormProof`. Let \(T\) map from a real
standard module with list `es` to one with list `ds`, and let \(S\) be an
\(O(n)\)-equivariant right inverse of \(T\). The data include a pairwise
disjoint list \(L\) of rotation slots and a natural number \(W(J)\) for
each list \(J\) of modes. Along those slots the iterated Fourier coefficients
satisfy \(c_J(Tu)=W(J)c_J(u)\) on \(O(n)\) when \(J\) has length \(|L|\).
The definition equips the \(O(n)\)-finite standard module of `ds` with the
`InvariantPositiveForm` whose pairing is
\[
  \langle f,h\rangle = \int_{O(n)} h(k)\overline{(S f)(k)}\,dk .
\]
Here \(dk\) is Haar probability measure. The order of the arguments makes
the form conjugate-linear in its first variable.

The diagonal is nonnegative by the pointwise Parseval identity
`RealTemperedForm.coeffs_zeroModes_mul_conj_eq_sum` and the integral
identity `RealTemperedForm.integral_eq_inv_mul_coeffs_zeroModes`. For a
bound \(D\) on the modes of \(f\) along \(L\), the diagonal equals
\((2\pi)^{-2|L|}\) times the integral of the sum of
\(W(J)|c_J(Sf)|^2\) over `modeLists D L.length`. This uses
\(f=T(Sf)\) to replace \(c_J(f)\) in each term. Since the diagonal is
real, expanding it at \(f+h\) and \(f+ih\) gives the imaginary and real
parts of conjugate symmetry. The same Library module supplies definiteness
by `eq_zero_of_integral_mul_conj` and \(O(n)\)-invariance by `form_rep`.

`realStandard_isUnitarizable_of_tempered` assumes that `ds` has total
rank \(n\) and each block has real exponent zero. It obtains the maps and
coefficients from `RealTemperedForm.chain`, with `es = ds.flatMap repl`.
That chain also supplies Lie equivariance of \(T\) on the real Lie
algebra. The identity `RealTemperedForm.form_lie` gives the sum of the two
Lie action terms as the pairing times the negative of a right derivative
of a determinant power. At real exponent zero the determinant power
is constant one. The derivative vanishes, giving the skewness condition
of `IsRealUnitarizableGKModule` for \(1\otimes X\) with \(X\) a real
matrix.

`exists_realTemperedBlockEquiv` assumes that `b : Block ℝ n` is irreducible
admissible, `ds` is a real Langlands parameter for `b`, and all exponents
of `ds` have real part zero. The parameter gives a nonzero
\((\mathfrak g,K)\)-map from the standard module of `ds` to `b.KFinite`.
It is injective by `realTemperedStandardIrreducible` in
`RealTemperedIrreducibleProof` and surjective by irreducibility of the block.
The theorem gives a linear equivalence whose forward map is a real
standard intertwiner. Finally, `real_isUnitarizable_of_isTemperedBlock`
uses the parameter of an irreducible admissible block tempered for
`realParameterSystem` and pulls the positive invariant form back along
this equivalence's inverse using `InvariantPositiveForm.comap`. Lie
skewness transfers because the inverse commutes with \(1\otimes X\).
