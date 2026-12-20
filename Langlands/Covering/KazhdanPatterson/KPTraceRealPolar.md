# The real polar factor

The real polar decomposition is used to specify the rotation to lift to
the Clifford spin group. For a real square matrix \(H\), define
\[
 P(H)=(H^{\mathsf T}H)^{1/2},\qquad U(H)=H P(H)^{-1}.
\]
These are `realPolarPositive` and `realPolar`. The formulas are total using
the continuous functional calculus and the matrix inverse in Lean. The
factorization and orthogonality results assume invertibility.

If \(H\) is invertible then its Gram matrix is strictly positive, so the
positive square root \(P(H)\) is positive definite. Continuity of the
square root on the positive cone and continuity of inversion at invertible
matrices give continuity of \(U\) on every continuous family of invertible
matrices. Direct multiplication gives \(U(H)P(H)=H\) and
\(U(H)^{\mathsf T}U(H)=1\). For positive determinant \(H\), the determinant
of \(U(H)\) is positive with square one, hence equals one.

For an orthogonal \(U\) and positive definite \(P\), the Gram matrix of
\(UP\) is \(P^2\). Its positive square root is \(P\), proving
`realPolar_mul_posDef`. For orthogonal \(L,R\), factoring \(LPR^{\mathsf T}\)
as \(LR^{\mathsf T}\) times \(RPR^{\mathsf T}\) then gives its orthogonal
factor. This identifies \(U(H)\) from any `RealSingularFrames` for \(H\).
It also gives \(U(LHR^{\mathsf T})=LU(H)R^{\mathsf T}\) and
\(U(H^{\mathsf T})=U(H)^{\mathsf T}\) for invertible \(H\).

For the row extension `realExtendRow t v H`, expansion in the first
column gives determinant \(t\det H\), and continuity in \(v\) follows
entry by entry.
