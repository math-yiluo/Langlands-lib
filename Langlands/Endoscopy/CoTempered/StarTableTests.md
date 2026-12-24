# Ordinary transfer tests on a packet table

`StarTableTestsStatement` is a criterion for the ordinary transfer diagram of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix C, pp. 171–173. It specializes `StarOrdinaryTransfer` to the local spectra of `PacketTable`. It takes `LocalIndependenceStatement` as a premise.

Use the disjoint union of the irreducible classes of the table groups. A full test specifies a group and a Schwartz–Bruhat test on it. It evaluates a formal character by projection to that group. Fix two complex subspaces of the formal character space, with endomorphisms $F,G$, and a natural multiplicity operator $J$ on the ambient spectrum. `Data` gives a bilinear evaluation for each full test. It requires interpolation on finite test sets within a fixed finite-dimensional space for each pair of inputs. It also requires simultaneous Jacquet descent on finite sets of individual ambient irreducibles and pairs of inputs, with $F$ and $G$ acting by the sum of their two separate actions.

The conclusion gives one `StarTransferTests` for these operators. For any table transfer choices, key and vector $s$, use the table split at $s+s_\psi$. The input vectors must be the sums of the occurrences at the negative and positive keys, respectively. Both factor Arthur elements must vanish. Two implications hold for the same tests.

* `Concentrated` gives `Graded` and `Other`. It requires the pairing on vectors supported on the indicated two groups to vanish off the ambient group and, in the full even orthogonal case, on the component complementary to the determinant of $s$.
* `Tensors` gives `Matched`. Each supported test must have a finite expansion on irreducible characters into supported tests matching single tensors. On homogeneous inputs the evaluation for each term is the ambient component index times the product of the connected evaluations, each divided by its own component index. The tensor uses the positive test first.

The hypotheses concern the given test pairings. The criterion does not establish interpolation, descent or existence of the matching expansions.
