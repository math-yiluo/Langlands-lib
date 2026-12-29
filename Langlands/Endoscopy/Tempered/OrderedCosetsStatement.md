# Finite coset tests for ordered orbital matching

`Langlands.Endoscopy.Tempered.OrderedCosetsStatement` derives the two [finite tests on lattice cosets](CosetTransferStatement.md) used in the regular coefficient calculation for AGIKMS, Appendix D.4, pp. 188–189. It allows the group acting on the source Lie algebra to be given in packet coordinates.

Work over a characteristic-zero nonarchimedean local field \(F\) with an algebraic closure \(K\). Take affine connected reductive groups \(G,H,L,R\) locally of finite type. Assume the maps from \(H\) to \(L,R\) exhibit a product on points of every test scheme. Fix a continuous linear isomorphism \(e\) given by their two differentials.

Use the same additive character \(\psi\) for the kernels \(P,Q,A,B\) on \(G,H,L,R\) respectively. Assume `OrdinaryIntegrals` for the ordinary data and \(P,Q\), including the kernel comparison, cutoff and disintegration hypotheses of [the ordinary kernel criterion](../Generic/OrdinaryKernel.md). The group Haar measure of \(Q\) pushes forward to the product of those of \(A,B\). The stabilizer measures of \(Q,A,B\) are compact normalized. The form of \(Q\) is the pullback of the product form \(\beta\) of \(A,B\).

Then \(e_*Q.dx=A.dx\otimes B.dx\) and
\[
  P.\mathrm{gamma}/Q.\mathrm{gamma}
  = \mathrm{fourierTransferFactor}(\psi,P.\mathrm{pairing.form},\beta).
\]
Use the convergent regular orbital rows indexed by `FactorIndex`, which includes independent choices of representatives on \(L,R\). Let \(J,M\) be any measured rows giving respectively the source distributions and the tensor products of the two factor distributions. The row equations for \(J,M\) are equivalent to ordinary matching after pulling the target test back along \(e\), and `CosetVolumes` holds.

For any additive Haar measure \(d=A.dx\otimes B.dx\), symmetry and nondegeneracy witnesses for \(\beta\), and scalar \(\delta\) satisfying \((P.\mathrm{gamma}/Q.\mathrm{gamma})\delta=1\), `CosetIntegrals` holds for \(J,M\) with measures \(P.dx,d\), pairing characters formed using \(\psi\), and multiplier \(\delta^{-1}\). The scalar hypothesis is needed only in this last assertion.
