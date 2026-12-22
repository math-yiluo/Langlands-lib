# Evaluation on omitted simple roots

`Langlands.Endoscopy.MW.CenterEvaluationStatement` gives the fixed-point
calculation used in Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.3.2 (1)–(2), p. 58, and in the proof of
I.3.3 (2), p. 61.

Let \(H\) be a based root datum, \(\Delta\) its simple indices, and
\(J\subseteq\Delta\) the indices of a standard Levi. A `StandardLevi`
also specifies the action of a group \(\Gamma\) by based automorphisms
preserving \(J\). The result assumes \(\Gamma\) finite. It may be the
image of the Galois action or the finite group obtained by adjoining
the pinned twist.

In the common dual torus \(\operatorname{Hom}(Y,\mathbb C^\times)\),
write \(Z_M\) for the annihilator of the simple coroots in \(J\) and
\(Z_G\) for the annihilator of all coroots. These are `StandardLevi.center`
and `dualCentre H`. Their fixed subgroups are `StandardLevi.fixed`
and `LocalDuality.pinnedFixedCentre`. Coroots of \(H\) give roots of
the dual group.

Every invariant assignment of nonzero complex numbers on the simple
indices that equals one on \(J\) is realized by a point of
\(Z_M^\Gamma\). Here the assignment is given on the full index set,
with no conditions on nonsimple indices. `StandardLevi.eval` evaluates
at representatives of the orbits in \(\Delta\setminus J\). The result
is independent of those representatives and the sequence
\[
  1\longrightarrow Z_G^\Gamma\longrightarrow Z_M^\Gamma
  \longrightarrow
  (\mathbb C^\times)^{\Gamma\backslash(\Delta\setminus J)}
  \longrightarrow 1
\]
is exact. The kernel is expressed by pulling the fixed ambient center
back along the inclusion of the fixed Levi center into the torus.

Finally for \(z\in Z_M\), the condition \(z/\gamma(z)\in Z_G\) for
every \(\gamma\) is equivalent to \(z\in Z_M^\Gamma Z_G\). This is the
criterion for a central change of representative to preserve the
condition that its cocycle take values in the ambient center.
