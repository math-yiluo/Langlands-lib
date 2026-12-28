# Finite generation across proper presentations

For the [quotient traces](ProperDescent.md) of a positive presentation, write $H(b,f)$ for the value at a full component class $b$. The following consequences of the [identity expansion](IdentityExpansion.md) use the shift and index conventions in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §§1.6 and 1.10](https://arxiv.org/abs/2410.13504v3). They apply to any group in the local table, including the full even orthogonal group.

`UnitCharacters` takes a finite list of irreducible labels, allowing repetitions. For every test $f$ on the identity component it requires

$$i(G)H(0,f)=\sum_j\Theta_{\pi_j}(f),$$

where $i(G)$ is the index assigned by the group kind. A packet realizing the shifted values supplies such a list. Evaluate at the Arthur representative, where the second shift cancels the first and all pairing weights equal one.

For `ProperTraces.unit`, choose a word mapping to the identity of the normalizer. Its trace on these tests is $H(0,f)$ by the kernel comparison. Its operator is the identity by normalization and the extension law, so multiplication by the index gives the ordinary character sum of the induced representations over the residual occurrences.

The two evaluations now give an identity expansion. The positive presentation forces positive degree, hence the component index is one or two. The identity expansion theorem and surjectivity onto residual support imply finite length for **every** inducing class, and therefore finite generation. If all the inductions are unitarizable, every label in the finite sum is unitary.

`ProperTraces.exists_iff` assumes unitarizability of the inductions in this presentation. Under `ProperTraces`, existence of a packet with the prescribed supported values and complementary vanishing is equivalent to finite generation of these induced representations over the complex group algebra. The forward implication uses the preceding character sum. The reverse implication constructs finite constituent lists and then a packet by descent.

Consequently one such presentation with finite generation suffices to supply a packet. For any other positive presentation with the same quotient traces, that packet already supplies the identity expansion. If the new inductions are unitarizable, `compare` identifies their marked summands with the packet, including restriction of the pairings, and proves the trace identity on every word and test. `packet_unitary` gives unitarity of every packet member. These results leave the supported trace comparisons, action laws, signed pairs in the disconnected case, and the indicated unitarity and initial finiteness assumptions explicit.
