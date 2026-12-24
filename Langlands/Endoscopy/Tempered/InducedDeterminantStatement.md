# Determinant action on an induced tempered packet

`InducedDeterminantStatement` isolates a representation-theoretic step in the even orthogonal application of AGIKMS, Remark D.2.2. It uses the packet and operator conventions of §§1.5–1.6 and §1.10. The question is how to obtain the determinant permutation of the ambient packet before comparing distributions restricted to the identity component.

Fix an operator system \(R\), a presentation \(q\) of a presented tempered parameter \(x\), and counts \(N\). Assume the residual packet has no repetitions and its members are tempered. Require a splitting of each induction with no repetitions, disjointness between different residual classes, the normalized operator and extension laws `Laws`, and preservation of temperedness `PreservesTempered`. The hypothesis `Assigned` identifies each marking satisfying `Labels` with the given packet up to renumbering. Then the ambient packet is paired and multiplicity free, its members are tempered, and its pairing satisfies `Labels` at \(q\).

For even orthogonal type assume regularity of the chosen Haar measure, a character \(\chi\) equal to \(1\) on the identity component and \(-1\) off it, and vanishing of the component determinant on the central vector. The last condition defines the character \(\epsilon\) (`detCharacter`) on the component quotient. The additional hypothesis `DeterminantTransport` asks, for every residual class \(c\), for some residual class \(d\) and an equivalence \(E\) from the \(\chi\)-twist of the induction at \(c\) to the induction at \(d\). It requires
\[
 T_d(n) E v = \epsilon(\bar n)\, E(T_c(n)v)
\]
for residual generators and good reflections, where \(T\) denotes the paired operator and \(\bar n\) the image of \(n\) in the component quotient.

The conclusion adds `Independent`, `ComponentTests` and `EvenAction` at \(x\). In particular the determinant twist permutes occurrences and multiplies the marking by \(\epsilon\). Constructing the equivalences \(E\) with the displayed covariance is a separate input.
