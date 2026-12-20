# The smaller packet mark with its ordinary parameter

`GoodPartMarkedStatement` implements the change of the marked scalar equation in AGIKMS, Lemma 7.1.1, pp. 119–120, at the level of the [packet family](StarPacketFamily.md). It combines [the smaller scalar datum](GoodPartStar.md) with the description of the ordinary L-parameter by the standard module.

`TemperedLabel` identifies a tempered representation by its group, packet key and occurrence and gives the trace presentation of its parameter over the common Weil group. This is the tempered representation in the standard data of the **inducing** class. It may differ from the tempered part of the highly non-tempered summand of the one-block induction.

Start with an original `StarMarked`, a good-part presentation and a smaller mark with matching ambient and tempered pairings. Supply the smaller standard data $(m,\tau_1)$ and their highly non-tempered enlargement, with $m_0=m+P$ for the original inducing multisegment. Assume the smaller inducing parameter is the sum of the parameter of $\tau_1$ with the segment parameters of $m$ and their conjugate contragredients, using the same segment coordinates. Assume equality of the gamma quotient germs.

The result constructs a `StarMarked` at the smaller occurrence and identifies its scalar factors and tempered packet occurrence. It preserves the base Weil identification, cuspidal label and families of Weil and segment representations, with the prescribed smaller standard data, ordinary tempered key and parameter. The ambient character value agrees, the residual value agrees at odd length, and the two equations are equivalent.
