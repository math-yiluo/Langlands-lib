# Lifting matrix Lang equations over a complete local ring

For a complete local ring with principal maximal ideal \((\pi)\), matrix
congruence at level \(r\) is equivalent to a difference of the form \(\pi^r Z\).
A sequence of compatible approximate roots converges entrywise by adic
completeness. The resulting equation holds by adic separation, and invertibility
of a lift follows from invertibility of its reduction by the determinant
criterion. Both matrix proofs below use these successive congruences.

Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio Math.
60 (1986), §1, printed p. 240, invokes Greenberg for the Lang maps on
hyperspecial stabilizers whose group scheme has connected special fibre.
Greenberg, *Schemata Over Local Rings: II*, Ann. of Math. (2) 78 (1963),
Proposition 3, printed pp. 264–265, constructs compatible solutions in
finite-level realizations using Lang's theorems.

Write \(\Phi\) for the action on matrix entries of a ring endomorphism fixing
\(\pi\) and acting by the \(Q\)-power on the algebraically closed residue
field, where \(Q>1\) is a power of its characteristic. For a prescribed
invertible matrix \(a\), the split equation has error \(\Phi(X)-Xa\).
If the error is \(\pi^rD\), adding \(\pi^rZ\) to \(X\) changes the error
by \(\pi^r(\Phi(Z)-Za)\). The residue equation for \(Z\) is additive
and has invertible linear coefficients on the two summands.

For inverse-transpose Frobenius, the equation has error
\(\Phi(X)^{\mathsf T}X-a^{-1}\). The correction to this error is
\(\pi^r(\Phi(Z)^{\mathsf T}X+\Phi(X)^{\mathsf T}Z)\) plus
\(\pi^{2r}\Phi(Z)^{\mathsf T}Z\). For \(r\ge 1\) only the first term
affects the next reduction. Transposition and multiplication by the
invertible residue matrices give the linear equivalences in this additive
equation. Both starting matrices and all additive corrections are obtained
from the residue-field results in `LangMatrixResidue`.
