# Depth-zero transfer and compatible extensions on nested orders

`exists_heisenberg_of_depthZeroTransfer` takes `SimpleCharacterTransferStatement`
and `HeisenbergRepresentationStatement` as premises. For two simple strata
of second index zero with the same parameter and supplied defining sequences,
it transfers the first depth-zero character and chooses a Heisenberg
representation of the transferred character on a finite complex coordinate
space. The untwisted intersection condition says that the two characters
agree at every element of both domains. This gives agreement in both orders.
The two inputs are Bushnell and Kutzko (1993), (3.6.1), printed p. 127
(PDF p. 139), and (5.1.1), printed p. 158 (PDF p. 170).

`exists_compatibleBetaExtension` starts with two such strata `M`, `S`, where
each lattice of the coarser chain `M.chain` occurs in `S.chain`. It takes simple
characters that agree on the intersection of their domains, a Heisenberg
representation of each character, and a beta-extension of the representation
on the coarser group. The supplied `NestedBetaExtensionInductionStatement`
gives an extension of the finer Heisenberg representation. The supplied
`NestedBetaExtensionTransferStatement` deduces the beta-extension condition
from this restriction and the same coinduction equivalence.

Write \(B=U(\mathfrak B_S)\), \(P=B\vee J_M^1\) and
\(\Gamma=B\vee U^1(\mathfrak A_S)\), where \(\vee\) is subgroup join.
The equivalence is obtained under
\(P\le J_M\), \(P\le\Gamma\) and \(J_S\le\Gamma\). It compares the
coinductions to \(\Gamma\) of the coarser beta-extension restricted to \(P\)
and the resulting finer beta-extension on \(J_S\).

The inputs correspond to (5.2.5)(i),(iii), printed p. 169 (PDF p. 181),
and the reduction in the proof of (5.2.7), beginning on printed p. 170
(PDF p. 182). Their application to arbitrary nested orders is (5.2.14),
printed p. 176 (PDF p. 188).
