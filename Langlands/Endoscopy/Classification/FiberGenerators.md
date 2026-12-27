# Determinant transport for repeated labels

[AGIKMS, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Remark 1.6.2, pp. 22–23, describes full even orthogonal packets and the determinant twist. The criterion here adapts [the generator argument](../Tempered/GeneratorAction.md) to packets in which a label can occur several times. The application uses the whole presentation of the intertwining relation in §1.10, pp. 29–31.

## From coefficients to a permutation

For a packet $L$, write $m(\pi)$ for the cardinality of the fiber over $\pi$. At zero the coefficient of the packet vector at $\pi$ is $m(\pi)$. When the pairing is constant on each fiber, the coefficient at the label of $j$ for any component $s$ is
\[
 m(L(j))\langle s,j\rangle.
\]
Both formulas follow by evaluating the finite sum of single-label vectors term by term.

`FiberTransport` for a determinant twist $d$ requires equal multiplicities over $\pi$ and $d\pi$, and the prescribed determinant ratio for the characters of **any** two occurrences over such labels. Assume independence of irreducible characters, the component test decomposition, vanishing of determinant on the central relation, and constancy of pairings on fibers. If the packet distributions vanish on the opposite component at zero and each standard generator, `fiberTransport_of_generators` applies the coefficient comparison first at zero to give equal multiplicities. At a standard generator the two coefficients now have the same multiplicity factor, positive because the first label occurs. Cancelling it gives the ratio on generators, which determines the character on the quotient. `FiberTransport.action` matches the finite fibers by equal cardinality and combines these bijections into a permutation of occurrences. It makes no claim that the chosen permutation is involutive.

## The whole presentation

For positive degree and dual-conjugation invariant block dimensions, with regular Haar measure in the even orthogonal case, `evenAction_iff_generators_of_constant` obtains the equivalence between the even action and these generator tests under fiber constancy. The forward direction uses the permutation directly. The converse uses the sign character and the residual spectrum comparison to apply the preceding argument.

`WholeModel.evenAction` supplies constancy from the whole model. Evaluating its value formula at $s+s_{\mathrm{Arthur}}$ cancels the second Arthur shift, leaving exactly the residual letter at $s$. Hence the operator tests at the identity and the residual generators give the required packet tests. The model and those tests are hypotheses.
