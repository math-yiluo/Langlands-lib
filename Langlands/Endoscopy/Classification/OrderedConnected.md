# Standard cuts for the connected packet operator

`OrderedConnectedStatement` compares the rational Aubert operator of
`LocalAubertOperators` with the cut expansion of `LeviExpansion`. It is an
internal change of coordinates in the connected case of the alternating
sum used by Xu, *On Mœglin's parametrization of Arthur packets for \(p\)-adic
quasisplit \(Sp(N)\) and \(SO(N)\)*, Appendix A, pp. 946–947, in the
calculation after (A.2).

Let \(D\) be a rational chart over a nonarchimedean local field \(k\), and
let \(e:G(k)\simeq L\) be the chart isomorphism of topological groups.
The field and the packet group have the same Lean universe \(g\), and
the representation spaces are in universe \(\max(g+1,r)\).
Suppose that the distinguished subgroup of \(L\) and the subgroup \(H\)
used for the cuts both contain every element of \(L\).

`RationalChart.StandardCuts` asks for a bijection \(p\mapsto I_p\)
from the cut indices to the subsets of the simple relative roots.
Under \(y\mapsto e^{-1}(y)\) on \(H\), the parabolic, Levi and radical
of each cut must be the standard subgroups for \(I_p\). The specified
rank is the rational character rank of the corresponding Levi scheme.
The cuts already carry admissibility proofs for the normalized Jacquet
modules and their normalized inductions.

The first assertion identifies distributions on **all** tests on \(L\).
For each irreducible admissible label \(\pi\), the inner distribution of
`D.atGroup` equals
\[
 \sum_p (-1)^{\operatorname{rank} X_k^*(M_{I_p})}
   \Theta_{i_{P_p}r_{P_p}(\pi|_H)} .
\]
Here each term evaluates on the restriction of the test to \(H\) with
the pullback of the Haar measure of \(L\) along the inclusion. On
\(G(k)\) the rational operator uses the pushforward of that same
measure along \(e^{-1}\). The comparison concerns induced distributions,
so there is no identification of independent choices of Levi measures.

The second assertion applies this comparison to `PacketTable.Operators`
at any key whose group is of kind different from `evenO`. It gives
`Models.Induction` for the chosen cuts and representative. This supplies
the corresponding single-group hypothesis in `OrderedCuts.Inputs` when
the standard subgroup and rank conditions hold. The full even orthogonal
case requires its own component calculation.
