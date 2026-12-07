# Unitarizability of tempered blocks of \(\mathrm{GL}_n(\mathbb C)\)

`complexStandardUnitaryForm n ds` equips the \(U(n)\)-finite functions in
the standard module of a list `ds` of complex character data with an
`InvariantPositiveForm` for `complexStandardRep n ds`. The form is
\[
  \langle f,h\rangle = \int_{U(n)} h(k)\overline{f(k)}\,dk ,
\]
where \(dk\) is Haar probability measure. The order of the arguments makes the
form conjugate-linear in the first variable. The construction uses
`ComplexPermutation.unitaryForm` from `ComplexPermutationKType`. Its
conjugate symmetry follows by conjugating under the integral, and its diagonal
is the integral of the squared norm. The same module supplies definiteness
and \(U(n)\)-invariance.

`complexStandard_isUnitarizable_of_tempered` assumes that `ds` has length
\(n\) and that each character exponent has real part zero. The identity
`ComplexTemperedComplement.unitaryForm_lie_add` expresses the sum of the
two Lie action terms in the invariance condition as a multiple of the
pairing. The multiplier is the negative of a right derivative of a
determinant weight. Under the tempered hypothesis this weight is constant
one, so its derivative vanishes. The form therefore witnesses
`IsComplexUnitarizableGKModule`, whose skewness condition uses \(1\otimes X\)
for \(X\) in the real Lie algebra of \(\mathrm{GL}_n(\mathbb C)\).

`complex_isUnitarizable_of_isTemperedBlock` assumes that `b : Block ℂ n`
is irreducible admissible and satisfies `IsTemperedBlock complexParameterSystem b`.
The parameter supplies a nonzero \((\mathfrak g,K)\)-map from the tempered
standard module to `b.KFinite`. Its kernel is zero by
`complexTemperedStandardIrreducible` in `ComplexTemperedStandardIrreducibleProof`,
and its range is all of `b.KFinite` by irreducibility of the block. The
proof pulls the form back along the inverse of this map using
`InvariantPositiveForm.comap`. Lie skewness transfers because the inverse
commutes with \(1\otimes X\). This gives `complexParameterSystem.IsUnitarizable b`.
