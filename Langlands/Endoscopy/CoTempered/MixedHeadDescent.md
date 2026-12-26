# Descent for the standard character of a mixed parameter

`MixedHeadDescentStatement` derives `MixedHead.Comparison` in the argument of AGIKMS, arXiv 2410.13504v3, §7.6, Lemma 7.6.1. It separates transfer of the standard character from identification of its irreducible heads. Write $x,y,z$ for the tempered remainder, the mixed parameter and the tempered diagonal parameter. The last two have the same group. `Maps.Laws` supplies the maps on component representatives, including the correction at zero.

For a representative $s$ at $y$, remove the new coordinate to obtain $v$ at $x$ and use `correct` to obtain $c$ at $z$. The sign of the new coordinate in $s+s_y$ selects the changing side. `Descent` asks that each supported test split on irreducible characters into finitely many supported terms. For each term, `DescentPiece` requires the following data.

* There are matching pairs at $s+s_y$ and $c$, with the principal exact sequence and matching tests of `ProductTests`.
* The ordinary induction datum `ECR.Parabolic.Induction` for the individual standard characters gives a contracted test. It expands pointwise into a finite weighted sum of supported tests matching at $v$.
* The connected tests on the changing side at $v$ match principal GL tests whose twisted traces, with the same weights, sum to the standard twisted trace. The opposite side has the same key and matches the common principal test.

Assume the principal identities on these keys, ECR2 at $x,z$, presentations and temperedness there, the two even orthogonal twist comparisons, `MixedKernelStatement` and `MixedHeadTransferStatement`. The resulting comparison retains the given erasure, correction and generator maps. In particular, the weighted standard character minus the weighted diagonal character is the component index at $y$ times the sum of the mixed endoscopic values. This calculation assumes the individual induction and GL descent formulas and the existence of matching data. It does not require the mixed packet to be tempered or use ECR2 at $y$.
