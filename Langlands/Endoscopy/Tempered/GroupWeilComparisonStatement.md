# The Whittaker quotient on a strongly regular toral image

`Langlands.Endoscopy.Tempered.GroupWeilComparisonStatement` specializes
the comparison in AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix D, proof of Lemma D.3.1, pp. 185–188, to ordinary diagrams and
the Langlands–Shelstad group factors of `TransferFactor.Whittaker`.
It uses the quotient on a related pair in the order of p. 186.

Let \(F\) be a nonarchimedean local field of characteristic zero and \(K\)
an algebraic closure. Use an ordinary context with groups \(G,S,H\), group
factor data satisfying `Weil.IsQuasiSplitTransferData`, and compatible
kernels \(P,U,V\) for a single additive character \(\psi\). Let \(B\) be
the geometric extension of the pairing of \(U\), and \(\pi\) the Lie map
from the simply connected cover to \(S\). Assume a rational vector on the
cover whose geometric image \(Y\) lies in the sum of the negative simple
root spaces and satisfies \(B(\pi X_j,\pi Y)=1\) for the pinned vectors.

There is a rational splitting \(q\) of the cover with simple vectors
\(\tfrac12 B(\pi H_j,\pi H_j)X_j\) for the simple coroot vectors \(H_j\).
Use any ordinary diagram with this new splitting and any factor choice
on it. Build the group choice \(Z\) from its torus inclusions, torus
identification, a-data and \(s_T\), allowing a point on the endoscopic
torus and auxiliary group data. Assume

* admissibility for the original splitting at \((h,Z.\mathrm{imageInG})\)
  and strong regularity of \(Z.\mathrm{imageInG}\),
* realization of the endoscopic root datum on the common torus by the
  inclusion in \(H\) composed with the inverse torus identification,
* detection of its roots by trivial evaluation of \(s_T\) on ambient coroots.

Then \(Z\) is also admissible for \(q\), and its `deltaZero` value
\(\delta\) for \(q\) is nonzero. There are complements to the two rational
toral Lie images with rational root space presentations and canonical
quadratic forms \(Q,Q'\). Write \(\gamma_Q,\gamma_{Q'}\) for their Weil
indices at \(\psi\). Given any three functions of the character with values
in \(\mathbb C^\times\), write \(\epsilon_S,\epsilon_T,\epsilon_{T'}\)
for their values at \(\psi\). For every factor \(\Delta\) satisfying
`IsWhittakerNormalized` with the original splitting and multiplier
\(\epsilon_T/\epsilon_{T'}\), one has
\[
 k=\frac{U.\mathrm{gamma}}{V.\mathrm{gamma}}
     \frac{\Delta(h,Z.\mathrm{imageInG})}{\delta}
   =\frac{\gamma_Q}{\gamma_{Q'}}\frac{\epsilon_T}{\epsilon_{T'}} .
\]
Both group values use the residue-normalized absolute value on \(F\).
The identities \(\gamma_Q=\epsilon_S/\epsilon_T\) and
\(\gamma_{Q'}=\epsilon_S/\epsilon_{T'}\) imply \(k=1\).
The existence of suitable group choices and the two arithmetic identities
remain inputs. The quotient concerns the quasi-split group \(S\).
