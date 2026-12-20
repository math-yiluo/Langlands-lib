# Epsilon factors of a finite weight decomposition

`WeightEpsilonStatement` gives the multiplicativity used on the dual
adjoint representation in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix
A.6, proof of Lemma A.6.1, pp. 154–155 (`agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

In the common closure over a p-adic field $F$, take an intermediate
field $E$, a reciprocity family and a local-constant assignment satisfying
`IsSystem`. Fix an additive character $\psi$ of $E$, a Haar measure $\mu$
and a geometric Frobenius lift. For continuous Weil–Deligne pairs $A$
and $B_j$ over $E$ and a pair equivalence
$A\simeq\bigoplus_{j\in J} B_j$ for a finite type $J$, the statement is
\[
 \epsilon(s,A,\psi,\mu)=\prod_{j\in J}\epsilon(s,B_j,\psi,\mu)
 \qquad(s\in\mathbb C).
\]
All factors are `conditionalEpsilonValue`, including the monodromy
correction at the same Frobenius. The index type may be empty or in a
larger universe than the carriers of the pairs.

For the application, $J$ is the subtype of an inversion set of dual Levi
weights, and one evaluates at $1/2$ with the self-dual measure. The pair
equivalence is an input. In particular the formula does not identify an
adjoint quotient representation with its weight spaces on its own.
