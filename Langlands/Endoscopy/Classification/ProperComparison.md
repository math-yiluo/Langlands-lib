# Endoscopic character identities from proper intertwining distributions

This is a conditional construction for parameters admitting a presentation with at least one inducing block. It combines the [supported comparisons](SupportedDescent.md) with the [finite generation criterion](ProperExpansion.md). The principal and ordered identities, the Arthur shift and the intertwining distributions follow the conventions of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §§1.6, 1.10](https://arxiv.org/abs/2410.13504v3).

Fix the parameter key $x$, the transfer choices and operators in the table, and a function $H(b,f)$ of a full component class and a group test. Write $s_\psi$ for the Arthur element. `ProperComparison` requires three comparisons.

* For a matching principal pair the twisted character is $H([s_\psi],f)$ on the corresponding connected test.
* At a representative $s$ and a supported test $f$, every finite matching sum of ordered transfers has value $H([s+s_\psi],f)$.
* In every positive presentation, each word $z$ and supported test $f$ admit a matching sum at $s=\operatorname{component}(z)+s_\psi$ with value equal to the intertwining distribution.

`ordered_single` uses a singleton sum. In `traces`, evaluate the sum supplied by the third comparison using the second. The two shifts by $s_\psi$ cancel, giving $H([\operatorname{component}(z)],f)$. With the action laws and, for the full even orthogonal group, signed pairs, this gives the [proper trace hypotheses](ProperDescent.md).

`ProperComparison.exists_packet` assumes these operator conditions and unitarizability of the induced representations for each positive presentation. It also requires **one** positive presentation for which the induced representations of all residual classes are finitely generated over the complex group algebra. `ProperTraces.exists_iff` constructs a packet realizing the supported values, with vanishing on the complementary component in the full even orthogonal case. Its identity character expansion gives unitarity and permits comparison with every positive presentation. Principal comparison and the singleton formula give the two endoscopic character identities.

`ProperPacket` collects these conclusions. At each positive presentation the marked action models the operators, the markings restrict to the residual pairings, the marked packet matches the constructed packet with occurrences and pairings, and every word has the required trace on **all** tests. The packet is unique up to matching by `PacketValues.unique` for the given shifted values. The character identities use the original table's transfer choices, including the packets used in their ordered factors. No identification with the preassigned packet at $x$ or change of those factors is asserted.
