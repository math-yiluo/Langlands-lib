# Recovery of normalized cuspidal inducing data and their exponents

`Langlands.Global.CuspidalInducingExponentRecoveryStatement` identifies the
two pieces of an inducing datum matched in Getz–Hahn Theorem 10.7.2.
Let \(T\) and \(T'\) be cuspidal realizations, each trivial on the positive
split centre of its general linear group, with complex exponents \(z\) and
\(z'\). If the twists \(T|\det|^z\) and \(T'|\det|^{z'}\) have the same
positive-rank cuspidal class, then \(z=z'\) and \(T\) and \(T'\) have the same
positive-rank cuspidal class. The class includes the rank and the equivalence
of all the finite, compact and differential operators at that rank.
[Full inducing-data rigidity](CuspidalInducingDataRigidityStatement.md)

The determinant twists use `HeckeCharacter.normPower`, the complex
power of the idelic norm through its real logarithm. The positive split
centre is the scalar image of the positive real ideles, with finite
components one. Over \(F\), a scalar with common archimedean value
\(e^t\) has determinant norm \(e^{(r+1)[F:\mathbb Q]t}\) in rank \(r+1\).
Thus the central action remembers the entire complex exponent, including
its imaginary part. [Norm-power normalization](CuspidalNormPowerTwist.md)

Apply this recovery to each matched full class in the conclusion of
`cuspidalInducingDataRigidity`. The same bijection then matches the
split-centre-trivial cuspidal classes, their ranks and their exponents,
with repetitions. The finite-place hypotheses of that rigidity theorem
give the matches. This proposition supplies the passage from its full
classes to the separated data.
[Inducing-data rigidity proof](CuspidalInducingDataRigidityProof.md)

Getz–Hahn (2024), Theorem 10.7.2 and Corollary 10.7.3, printed p. 287
(PDF p. 299), give the uniqueness of the inducing pairs. The
decomposition \(T=|\det|^z T^1\) preceding Theorem 10.7.5 on printed p. 288
(PDF p. 300) fixes the sign and the split-centre normalization.
Jacquet–Shalika II (1981), Theorem (4.4), printed p. 809 (PDF p. 34), gives
the matching in terms of full cuspidal classes. The proposition here is
the comparison of these two forms on a matched pair.
