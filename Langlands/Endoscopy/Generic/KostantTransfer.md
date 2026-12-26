# The distinguished coefficient in transfer to two factors

`KostantTransferStatement` combines the normalization at an ordinary
Kostant index with transfer on scaled charts. This is a derived step in
the local sign computation used for AGIKMS, *Local Intertwining Relations
and Co-tempered A-packets of Classical Groups*, Appendix D.3, pp. 184–185.

Work over a nonarchimedean local field of characteristic zero with a
unitary additive character. Fix a source germ model \(A\), two factor
models \(B,B'\), their tensor expansion \(T\), and a common family of
indices for the three measured orbital rows. Use the locally compact,
totally disconnected groups, Haar measures, module actions, admissibility
and irreducibility hypotheses of `TensorTransferStatement`.

Let \(P,P'\) be Lie kernels for the same character on the two sides of
an ordinary datum. Identify the quadratic values of the two model forms
with those of the kernels by additive homeomorphisms. Assume the two
Kottwitz identities of the specified Weil data \(E\). At a selected
ordinary row and source index assume the transfer factor equals
`normalizedNilpotentFactor E.Δw E.Δopp 1`. Require that this value is
also the regular slice coefficient \(\Delta(r_0)\) at the chosen source
orbit. Only the value at that index is used to connect the ordinary row
to the slice coefficients.

Assume the following local inputs.

* The two finite rectangular tests hold with the kernel ratio
  \(P.\mathrm{gamma}/P'.\mathrm{gamma}\) in the Gauss equation.
* The three dimensions have the specified rank differences. Each germ
  has the indicated invariant fibre and the group matching relation
  satisfies `FactorNeighborhoods` on the three charts.
* The square powers contract, the dilation radius has norm less than
  one, and the three rays eventually rescale simultaneously with source
  multiplier the product of the other two.
* Regular slices at the distinguished row have coefficients \(\Delta\)
  on the source and one on each target.

Write \(\epsilon=E.\epsilon_T(\psi)/E.\epsilon_{T'}(\psi)\) and
\(s=E.\mathrm{extra}\). Then \(\Delta(r_0)=\epsilon s\). The kernel
ratio equals \(\epsilon^{-1}\) exactly when \(s=1\). The model Fourier
transfer factor times \(\Delta(r_0)\) always equals one under these
hypotheses. There are product rows realizing the tensor distributions
for which `GermModel.TransfersTo` holds at every scaling sequence, using
the given group matching relation and the Lie row equations.
