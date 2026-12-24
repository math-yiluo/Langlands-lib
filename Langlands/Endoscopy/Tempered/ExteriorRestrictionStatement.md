# Restriction of a packet with an exterior component

`ExteriorRestrictionStatement` gives an intermediate result for the
connected restriction in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Remark 1.6.2 on pp. 22–23 and Remark D.2.2 on p. 182. It concerns the
exterior case of the Whittaker multiplicity question in Lemma 2.1.1(b)
and Remark 2.1.2 on p. 34.

Fix a packet table at $x$. Write $G$ for the full group, $H$ for the
open identity subgroup and $\pi_b$ for the full model of occurrence $b$.
Assume `B.Paired x`, so in particular each pairing value is a sign.
Assume that the full representation labels are injective on occurrences.
Take `ResidualComponent B x s ε` with $\varepsilon\ne1$. This forces the
even orthogonal case and $s$ outside the plus subgroup. In particular
the hypothesis gives a determinant character with kernel $H$, an
exterior involution, independent full characters, tests on the two
components and a determinant action on the packet. The latter includes
the precise parity rule for the pairing. This rule is stronger than
stability of the set of labels under determinant twist.

Then $\pi_b|_H$ is admissible and irreducible. For each $b$ there is a
distinct $c$ with opposite sign at $s$, and

$$
 \pi_a|_H \simeq \pi_b|_H \quad\Longleftrightarrow\quad
 a=b\ \text{or}\ a=c .
$$

For $N\le H$ and a character $\psi$ on $N$, suppose the Whittaker
space of each admissible irreducible $H$-representation in the packet
models' universe has dimension at most one for the transported datum.
Then `Outer.AtMostOne N ψ` holds for each $\pi_b$. This implication
requires no detection of the action on the Whittaker spaces. It can
therefore supply the multiplicity bound used in such detection.

The assertion concerns the fibres of restriction within this packet.
It gives no formula for the index on a different group such as the
inducing Levi. Without an exterior component, a full member can
restrict reducibly and the argument for this multiplicity bound need
not apply.
