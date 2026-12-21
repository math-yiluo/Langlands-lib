# Finding the two marked quotients in the mixed case

`MixedMarkedStatement` formulates a packet-table application of the Jacquet argument in AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §7.6, pp. 134–136, especially Lemmas 7.6.1 and 7.6.2. It concerns the same-type branch of case (4c) of Lemma 7.2.3.

Fix the outer occurrence `j`, the mixed action `A`, the chain `C` with endpoints $d,t$ and multiplicity $m$, and the expansion of the parameter for the scalar problem. Suppose that the labels in the initial multiset are self-dual. The conclusion is that `MixedCase.Same` is inhabited. In particular it supplies an inner inducing occurrence whose standard quotient is the marked residual class. It identifies the tempered label for every summand above that occurrence with the marked ambient quotient, and reads the sign on the erased coordinate as the corresponding generator value. The label and its Jacquet data belong to a single derivative system.

## Input data

* `Embeds` records an embedding into induction from the product on the negative cuspidal line of `JacquetWord`, with $k=m-1$ short factors and length $s=(t-d)/2$ for the string. It includes the finite-length and irreducibility hypotheses, the rank bound, the individual Jacquet multiplicities read by the line and the Aubert exchange with the positive operators. The two specified classes are the images under this exchange of the names of the end representations.
* `Data` assumes the normalized split and its comparison with the outer packet, including the component and duality identifications. A Jacquet table realizes the original swap and its enlargement. Two inner tempered fibers cover the standard modules on the indicated parameters for the same operator `I`. The enlarged presentation adds one good pair, preserving the old labels, and the erased coordinate selects one of the new places. The two quotient families are on different groups.
* The residual class is assumed non-tempered, and the first embedding and the base tail data are given. For a different line or a block below $d$, the enlarged tail data and the second embedding are also required. For a block on the same line at or above $t$, `top` instead gives `MixedLabel.AtTop` whenever the two quotient equalities hold.

These are hypotheses on the realizations. Neither inner occurrence is supplied as a marked choice. The statement isolates how to recover the choices and the data used by the scalar step. It does not construct the realizations or assert the final scalar equation.
