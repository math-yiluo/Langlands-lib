# Epsilon factors of opposite weights with monodromy

`WeilDeligneProductStatement` concerns the common-closure model of a
p-adic field $F$ at an intermediate field $E$. Take a reciprocity family,
a local-constant assignment satisfying `IsSystem`, an additive character
$\psi$ on $E$ and a self-dual measure $\mu$. Fix a Weil element $w$ with
reciprocity image $-1$ and a geometric Frobenius lift $\Phi$. For two
Weil–Deligne pairs $A,B$ with continuous underlying Weil representations
and an equivalence $A^\vee\simeq B$ of pairs, the statement is
\[
 \epsilon(s,A,\psi,\mu)\epsilon(1-s,B,\psi,\mu)=\det(A(w))
 \qquad(s\in\mathbb C).
\]
Both epsilon values are `conditionalEpsilonValue` with the same $\Phi$.
Each includes the determinant of $-q_E^{-s}\Phi$ (respectively
$-q_E^{-(1-s)}\Phi$) on the inertia invariants modulo their monodromy
kernel. The right side uses the determinant of the underlying continuous
exact class. The local-constant assignment and other field data are
inputs.

The specialization $s=1/2$ is the epsilon product for opposite weights in
AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Appendix A.6, proof of Lemma A.6.1,
pp. 154–155 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
That proof invokes Tate (1979), (3.6.8). The spectral formulation here
uses the twist by $s-1/2$ and its contragredient, and includes the
monodromy corrections for general pairs. Identifying the two weight
representations of a particular parameter with such dual pairs is a
separate application.
