# Stable faces of the longest fixed Weyl cell

The fixed-cell sum for an ordinary Coxeter system in `ComponentFixedWeyl`
uses removed simple roots. Write $J$ for the inducing subset, $J^*$ for
`associatedSubset cs J`, $p$ for its complement and $w$ for
`longestRep cs J`. The hypotheses are a diagram action as in `Diagram`,
an involution on a finite set of Levi roots and an equivariant bijection
$e$ of those roots onto $J^*$.

`face` sends a removed Levi face $t$ to $p\cup e(t)$. The two parts are
disjoint, and the map identifies stable Levi faces with the stable faces
containing $p$. The proof takes the preimage of each such face under the
inclusion and uses equivariance to reflect stability. Its retained roots
are $e(t^c)$. By `simpleImage_associatedFinsetEquiv` conjugation by $w$
sends those roots to `label`, a subset of $J$. The function `unlabel`
recovers $t$.

`levi_sum` applies `alternating_sum`, then changes indices by this
bijection. Orbit counts add on the disjoint union, and `orbitCount_map`
identifies the second count with the Levi count independently of order.
Thus the surviving sum is the Levi sum with weights evaluated at $w$
and `label`, multiplied by

$$
(-1)^{\#(p/a)}=(-1)^{|p|}\operatorname{orientationSign}(a,p).
$$

Here $a$ is the diagram involution on the ambient roots. The equality
uses `neg_one_pow_card_mul_orientationSign`. This internal calculation
isolates the orientation in the comparison of the terminal complex with
opposite induction in AGIKMS, Appendix B, §§B.2–B.5. It concerns arbitrary
complex weights indexed by a representative and an intersection subset.
