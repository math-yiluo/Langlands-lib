# A marked component test from two varying columns

`ComponentColumnTestStatement` is a conditional form of the comparison in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Lemma 6.4.3, Theorem 6.5.1, and Corollary 6.5.2, §§6.4–6.5, pp. 109–119. It uses the component-tempered standard modules of `ComponentStarRows` and works on the actual binary induction at the specified inducing occurrence.

Fix a `ComponentSelection` and suppose the ambient packet is multiplicity-free and the count admits the given splitting. Write $A$ for the ambient flip value at the matched occurrence and $E$ for the central generator value at the selected tail. The required scalar is $A$ in even Arthur length and $A/E$ in odd length.

`ComponentScalarEvidence` allows any of three inputs.

* For a bad-parity block, retain the residual key with empty multisegment or give equality of the inducing parameter characters as in `ComponentBadEquation`.
* At length one, retain the residual key with empty multisegment and supply the trace catalog and agreement of pairings of `ComponentCentralEquation`.
* Give residual dualities and an intertwiner of infinitesimal parameters, together with the equality between the sign from the difference of Artin orders and the required scalar.

`ComponentColumn` asks for the two columns in a family of fibers with the upper rectangle and the raw comparison on a punctured neighborhood. The two multipliers are a common function times the respective normalized Artin gamma factors. Only coefficients of the two composites are required to be analytic at zero. There the identifications are natural and carry the actual binary operator to the paired maximal operator. The selected standard module embeds in the sorted induction with nonzero vertical composite. In faithful coordinates on sections, its values come from the selected middle space and the top operator acts through the middle operator. On that space the middle action is trivial in even length or for an absent generator and is given by the central pairing in odd length with a generator.

These hypotheses imply `ComponentStarTest`, including the analytic extension, the selected image and top action, and commutation up to that same scalar on the whole sorted induction. The result does not construct the varying family or establish the general Artin order comparison.
