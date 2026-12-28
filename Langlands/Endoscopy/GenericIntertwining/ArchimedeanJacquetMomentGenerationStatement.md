# Reduction to the ordinary Whittaker equations

`JacquetMomentGeneration` gives a sufficient condition for `EntireJacquet`
for a generic cell, a unitary inducing representation and a smooth Whittaker
form. Write \(C_s\) for `P.positiveConeTranslate s` and
\(\delta_j\) for `P.determinantShift j`. Assume absolute convergence
of the Jacquet integral on all smooth sections for every \(x\in C_s\).

`JacquetGrading R χ` supplies \(D\) and a finite ordered list of vectors
\(X_i\) of positive nondecreasing integral degrees \(w_i\) for
\(\operatorname{ad} D\). The vectors of each positive integral degree
span its eigenspace. The one-parameter groups of the \(X_i\) lie in
the character group domain \(U\). A real-linear complex-valued form
\(\psi\) gives the derivative of \(\chi\) at zero along each such
group and vanishes on eigenspaces of integral degree greater than one.
The partners \(Y_i\) have degrees \(1-w_i\), with
\(\psi([X_i,Y_i])\ne 0\) and \(\psi([X_k,Y_i])=0\) for \(k>i\).

`ShiftedDual σ s j` consists of families of algebraic complex-linear
forms \(L_x\) on the smooth induction at \(y=x+\delta_j\), indexed by
\(x\in C_s\). `ShiftedContinues t L` asks, for every smooth profile at
zero, for a scalar function of \(y\) analytic along all complex affine
lines on \(C_t\). Its value at \(y=x+\delta_j\) must equal \(L_x\)
on the flat section of that profile for all \(x\in C_s\cap C_r\)
for some profile-dependent \(r\).

`JacquetMomentSpaces` asks for one complex subspace of these families
per degree \(j\). It must contain the integrals with all multipliers
\(e(n^{-1}c.\mathrm{long})\) for \(e\) in `P.nilradicalCoeffSpace j`
and be stable under precomposition by infinitesimal translation.
Every member satisfying
\(L_x(d\pi_y(X_i)F)=\psi(X_i)L_x(F)\) for every \(i,x,F\) must
satisfy `ShiftedContinues t` with the same \(t\) for all degrees.
The conclusion is an entire Whittaker family agreeing with the
unweighted Jacquet integrals in a translated chamber.

This is an internal consequence of `JacquetMomentVanishing` and
`GradedWhittakerGeneration`. The former puts the moments in a finite
level of the twisted word filtration. The latter applies on the dual
with negative character derivative. The subspace of continuable families
is stable by `FlatCombination.derivative`, so the ordinary equations
suffice for the moments. `JacquetMomentShift` and `ScalarJacquetGluing`
then recover the family. Neither the existence of the grading nor the
existence of the indicated invariant subspaces is asserted here.
