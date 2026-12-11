# \(K\)-finiteness of the Lefschetz density

`LefschetzDensityKFiniteStatement` says that for a finite-dimensional
continuous Hilbert representation \(F\), a bounded endomorphism \(\theta_F\),
and a linear map \(L\) on the complexified Lie algebra, the restriction of
`R.lefschetzDensity F θF L` to the maximal compact subgroup \(K\) is
continuous and has finite-dimensional span of left translates. The
corresponding density operator belongs to `R.kFiniteDistributionAlgebra`.

The density is the trace coefficient of \(F\) times a determinant made
from coefficients of the inverse adjoint action. These coefficients each
have finite-dimensional spans and continuous \(K\)-finite functions form
an algebra. This gives the \(K\)-finite input for the multiplier
construction in the proof of Labesse, *Pseudo-coefficients très cuspidaux
et K-théorie*, Math. Ann. 291 (1991), Proposition 12, printed p. 616.
