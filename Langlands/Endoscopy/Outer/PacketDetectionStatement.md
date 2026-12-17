# From individual traces to the outer packet test

`PacketDetectionStatement` applies to a fixed test $f$ of the full group and a
pair $y$ of connected tests, with the prescribed support and matching for $s$.
The hypotheses on the three families of character evaluations are pointwise.
The statement evaluates the stable distribution and specializes to
`Tempered.DetectsOuterGeneric` when the chosen family contains the packet.
It makes no assertion that such a matching triple exists. In applications
the three pointwise formulas come from local character expansions on tests
produced by descent.

The two factors have kind `symplectic`, corresponding to odd-dimensional
standard parameters on the two sides of a negative determinant element in
even orthogonal type. Assume their Arthur elements vanish. For each side use
a function on the **occurrences** of its packet, $b$ or $c$, satisfying
`Single`. Exactly one occurrence has value one and every other value is zero.
In the intended case these are indicators of the unique generic occurrences
in the two tempered symplectic packets. Assume the individual traces on the
respective tests equal those functions. Then each `connectedValue` is one.
Indeed it is the sum weighted by the character at the zero class, divided by
the component index. The weight is one for every occurrence and the symplectic
index is one on each side. Thus the product `value y` is one.

On the full group take any family of admissible irreducible classes $\pi_j$,
an involution $\epsilon$ preserving $U,\chi$, and assume `AtMostOne` for each
space of Whittaker functionals. Suppose the individual character evaluations
of $f$ are the `whittakerTrace` values for the respective models. Then they
satisfy `ActsBy` by the trace criterion. This step concerns the full Haar
trace `B.S.theta` without division by two. All three evaluations use the Haar
measures of `PacketTable`, with the connected tests extended by zero. The
factor $1/2$ for the even orthogonal source belongs to the packet distribution
in ECR2, which is not used here.

If every full packet label equals some $\pi_j$, the same evaluation formulas
hold at every packet occurrence. Use $f,y$ with coefficient one on a singleton
to obtain `DetectsOuterGeneric`. In particular one may take the occurrence
family itself when exactly two extensions of the connected generic member
have one-dimensional Whittaker spaces and all others have zero spaces. The
argument only needs covering of the labels and the stated dimension bound.
It also applies to families larger than the packet. Finiteness of the family
is needed for a simultaneous choice by descent, and is unnecessary for this
evaluation of given tests.

This is an internal consequence of the formulas in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §1.2 p. 17, §1.6
pp. 22–23, §2.1 Lemma 2.1.1 and Remark 2.1.2 p. 34. Compare Remark D.2.2
p. 182 for the separate connected-group calculation. The citation is
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
