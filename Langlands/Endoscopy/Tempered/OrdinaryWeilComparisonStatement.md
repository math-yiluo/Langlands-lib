# Weil indices and the first factor on an ordinary Lie diagram

`Langlands.Endoscopy.Tempered.OrdinaryWeilComparisonStatement` isolates the
quasi-split comparison in AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix D, proof of Lemma D.3.1, pp. 185–188. The application to the regular
coefficient is in D.4, p. 189.

Work over a nonarchimedean local field \(F\) of characteristic zero with
algebraic closure \(K\). Use an ordinary context with groups \(G,S,H\), with
\(S,H\) connected reductive, and compatible Fourier kernels \(P,U,V\) for
the same additive character \(\psi\). Write \(B\) for the geometric extension
of the form of \(U\), and \(\pi\) for the Lie map from the simply connected
cover of the derived group to \(S\). Assume a rational vector \(Y_0\) on the
cover whose geometric image \(Y\) belongs to the sum of the negative simple
root spaces and satisfies \(B(\pi X_j,\pi Y)=1\) for the pinned vectors \(X_j\).

There is a rational splitting with simple vectors
\[
  \tfrac12 B(\pi H_j,\pi H_j) X_j
\]
for the simple coroot vectors \(H_j\). For any ordinary diagram and factor
choice \(c\) with this splitting, use the diagram to pull the torus of \(H\)
back to the torus of \(S\). Assume finite root data for these two embeddings
over \(K\), Galois equivariance of the ambient pairing, inclusion as a root
subpairing, detection of the roots of \(H\) by trivial evaluation of \(c.sT\)
on ambient coroots, and chi-data for the ambient roots.

The conclusion gives a choice \(c_0\) for the original splitting preserving
the a-data and \(s_T\), rational complements \(W,W'\) to the two toral Lie
images, rational root space presentations on them, and canonical quadratic
forms \(Q,Q'\) for those presentations. Write \(\gamma_Q,\gamma_{Q'}\) for
their Weil indices with \(\psi\). For any unit-valued functions
\(\epsilon_S,\epsilon_T,\epsilon_{T'}\) of the additive character (evaluated
at \(\psi\)) and common remaining factor \(w\in\mathbb C^\times\), set
\[
 \Delta_w=\frac{\epsilon_T}{\epsilon_{T'}}(c.I\,w)^{-1},
 \qquad \Delta_{\rm opp}=(c_0.I\,w)^{-1}.
\]
With pairing factor one the comparison is
\[
 k=\frac{U.\mathrm{gamma}}{V.\mathrm{gamma}}\,
       \frac{\Delta_w}{\Delta_{\rm opp}}
   =\frac{\gamma_Q}{\gamma_{Q'}}\frac{\epsilon_T}{\epsilon_{T'}}.
\]
Thus \(k=1\) if the two Kottwitz identities
\(\gamma_Q=\epsilon_S/\epsilon_T\) and
\(\gamma_{Q'}=\epsilon_S/\epsilon_{T'}\) hold. The identities, identification
of the common remaining factor in transfer, and replacement of the kernel
on \(S\) by the one on the inner form are separate inputs to the application.
