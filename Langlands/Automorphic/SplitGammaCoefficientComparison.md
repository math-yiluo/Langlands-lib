# The matrix gamma order from one coefficient with an arbitrary Haar measure

The compact-open test for a specified nonzero coefficient uses the construction
in `GodementJacquet.Padic.exists_matrixIntegral_one` on a coset where the given
coefficient is nonzero. A compact open subgroup of the right stabilizer of the
coefficient has determinant norm one. The coefficient and determinant weight
are therefore constant on its coset through a point where the coefficient is
nonzero. The characteristic function of the image of this coset in the matrix
space yields a matrix zeta integral equal to that nonzero constant multiplied
by the positive finite Haar mass of the coset.

The integrability transfer is the convergence counterpart of the integral
identities in `SplitSimpleAlgebraGammaExists`. The natural determinant power
cancels the density of the multiplicative measure relative to the additive
measure on the invertible matrices. The zero extension removes the singular
locus. For the dual integral, transpose preserves the additive matrix measure,
and inversion on the split algebra becomes inverse transpose on the matrix
coefficient. These steps implement the change of variables in the split case
of Godement–Jacquet, *Zeta Functions of Simple Algebras* (1972), Theorem 3.3.

The chosen test has a nonzero forward rational continuation. If the supplied
Haar measure on the algebra is \(\lambda\) times the transported product
measure, the Fourier transform also acquires a factor \(\lambda\). Write \(d\)
for the positive determinant-density normalization. The forward and dual
continuations on the algebra then equal the respective matrix continuations
multiplied by \(\lambda d\) and \(\lambda^2 d\). The convergence transfers
give the two right half-planes required by `HasShiftedSimpleZetaValue`.
Applying the singleton functional equation and the normalized matrix equation
to these continuations gives two equalities in \(\mathbf C(X)\) with the
same reflection \(X \mapsto q^{-1}/X\). Reflection fixes the scale constants.
Cancellation of the nonzero scaled forward continuation shows that the
supplied gamma factor equals \(\lambda\) times the matrix gamma expression.
The order at \(X=0\) is unchanged because \(\lambda\) is a nonzero constant.
