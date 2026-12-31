# Minimality and the zero Levi for the complex classical Borel pairs

For the upper triangular Borel pairs of complex symplectic, odd special
orthogonal and split even special orthogonal groups, the Levi is commutative,
the pair is minimal, and the Lie algebra of its zero Levi is abelian. The
argument includes the split orthogonal plane.

For the ambient even special orthogonal group, `evenComplexStructure` is
multiplication by $i$ on Lie algebra matrices. It uses `FormLie.complexStructure`
from `ArchimedeanFormComplexStructure`, since the defining form is bilinear
over the complex numbers. The Gram matrix of the split form has ones on the
antidiagonal and zeros elsewhere. Reversal of the indices is involutive, so
the matrix is symmetric. The theorem `ClassicalForm.evenSO_connectedSpace` in
`ArchimedeanSpecialConnected` uses this symmetry to prove connectedness
in every rank.

The lemmas `bcBorel_levi_offDiag` and `evenBorel_levi_offDiag` from
`ComplexClassicalPrincipalSeries` give diagonality. The results
`commute_of_diagonal` and `isMinimal_of_commute` in `ComplexDiagonalInduction`
then give commutativity and minimality.

The Lie algebra assertion uses `zeroLevi_abelian_of_commute`, valid for any
parabolic pair with commutative Levi. Every element of the zero Levi is
central in that subgroup. Its adjoint action there is trivial. For Lie
algebra elements $X,Y$, the curve $s\mapsto\operatorname{Ad}(\exp(sX))Y$
is therefore constant. Its derivative at zero is $[X,Y]$ by
`hasDerivAt_adjoint_exp_smul_apply`, so this bracket vanishes.
