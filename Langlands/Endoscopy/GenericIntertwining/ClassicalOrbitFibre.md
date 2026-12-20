# Fibres of the orbit sum on positive classical coroots

This is a coordinate lemma for the rank-one factors in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix A.6, proof of Lemma A.6.1, pp. 155–156.
The issue is that a short root and its double enter one rank-one factor.

Fix standard classical Levi data `L` and write $\sigma$ for the action
`L.galois.act` on $\mathbb Z^n$. The hypothesis `Form` allows the identity,
the last-coordinate sign change in even orthogonal type, and negative
coordinate reversal in linear type. The last case in odd dimension is
called `OddUnitary` here. The positive set is the ambient absolute
coroot system's positive half, including the Levi coroots.

The label of a fixed positive coroot is the coroot itself. The label of a
moving positive coroot $\alpha$ is $z=\alpha+\sigma\alpha$. Every label
is fixed, and `ClassicalOrbitFibreStatement` gives the following alternatives
for the entire fibre of a label $z$.

* It is $\{z\}$ with $z$ positive, outside the odd unitary case.
* It is $\{\alpha,\sigma\alpha\}$ for a moving positive coroot, with
  $z=\alpha+\sigma\alpha$ outside the positive set.
* It is $\{z,\alpha,\sigma\alpha\}$ in the odd unitary case, with
  $z=\alpha+\sigma\alpha$ positive.

In particular a fixed positive coroot in odd unitary type always occurs
in the third alternative. This statement describes indices. To evaluate
an epsilon factor one still needs the action on the corresponding lines.
