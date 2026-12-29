# Auxiliary packets and the determinant under Aubert duality

`AuxiliaryDualRowsStatement` is a compatibility result for the auxiliary packet rows in the late comparison. It uses the construction in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Theorem 5.4.1, pp. 102–103. Under exchange of the two $\mathrm{SL}_2$ factors the occurrence labels become their Aubert duals and the pairing acquires a character independent of the occurrence. The application concerns products of local characters in Arthur, *The Endoscopic Classification of Representations*, §7.4, (7.4.9)–(7.4.16), and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §8.4, (8.4.4)–(8.4.10).

Take an Aubert row and an assignment of its constructed packet to the given table up to renumbering. `SourceAction` asks for multiplicity freedom and `EvenAction` on the original tempered packet. In even orthogonal type two compatibility conditions enter.

* `PreservesDet` requires a representative of each corresponding source class with the same determinant parity as the chosen target representative.
* `DualTwist` requires the supplied duality to commute on the transported old labels with each determinant twist realized on the models by the character of the component quotient.

The first conclusion is multiplicity freedom and `EvenAction` on the table packet at the exchanged key. In the determinant rule the common correction character multiplies both sides, so the permutation still acts on pairings by the parity character. This is a deduction with explicit compatibility conditions. It does not establish either compatibility for a particular realization of the duality.

For the application take a key in `GlobalCase`, simple lifts, auxiliary places and the dual rows of `LatePositive`. Assume `SourceActions` at those places. Under `LatePositiveStatement` and `LateAssemblyStatement` there exists an assembly on the same places with the sign-defined subsets, and the resulting globalization satisfies `Rows`. These multiplicity and determinant conclusions apply to the auxiliary packets. No multiplicity restriction is imposed on the distinguished packet.
