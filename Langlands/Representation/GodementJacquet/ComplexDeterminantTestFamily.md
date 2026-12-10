# Complex determinant distributions on holomorphic families of tests

Let \(n>0\), let \(dX\) be an additive Haar measure on \(M_n(\mathbf C)\), and let \(m\) be an integer. The tests \(\Phi_u\) are smooth in the matrix variable, jointly continuous in \((u,X)\), and entire in \(u\) at each matrix. They have a common compact support. `ComplexDeterminantTestFamilyStatement` gives a jointly entire function of \((u,z)\) agreeing on \(\operatorname{Re}z>0\) with

\[
\left(\prod_{j=1}^n \Gamma_{\mathbf C}(z+j+|m|/2)^{-1}\right)
\int_{M_n(\mathbf C)}
\Phi_u(X)\left(\frac{\det X}{|\det X|}\right)^m |\det X|^{2z}\,dX .
\]

The determinant weight is set to zero at singular matrices. `complexDeterminantExponentialTestFamily` specializes to \(\Phi_u(X)=\Phi(X)\exp(uL(X))\) for compactly supported smooth \(\Phi\) and smooth complex-valued \(L\). For a smooth positive factor \(a(X)\), taking \(L(X)=\log a(X)\) gives the spectral power \(a(X)^u\).

On the initial half-plane the norm of the determinant weight equals \(|\det X|^{2\operatorname{Re}z}\), including at singular matrices. The norm of the full kernel is continuous there. On a small closed parameter ball times the common support, it has a constant bound. The characteristic function of the support times that bound is integrable. `differentiableAt_integral_of_integrable_bound_on_ball` gives joint holomorphy of the integral on the initial half-plane.

For each fixed \(u\), the compact smooth test is a Schwartz function, so `complexDeterminantContinuation` gives an entire continuation in \(z\). The proof applies `compactParameterJointEntireContinuation` on disks translated to each parameter center. The identity theorem in \(z\) identifies each local continuation with the chosen family of entire slices, proving joint holomorphy everywhere.

The determinant integral in (5.1) of G. I. Olshanskii, *Intertwining Operators and Complementary Series in the Class of Representations Induced from Parabolic Subgroups of the General Linear Group over a Locally Compact Division Algebra*, uses a parameter-dependent test. See §§5.4–5.5, Math. USSR-Sb. 22 (1974), pp. 253–254. The Lean proof derives joint continuation from the fixed-test normalization and the local continuation theorem.
