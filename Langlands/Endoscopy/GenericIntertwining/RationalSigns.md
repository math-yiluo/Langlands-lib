# Signed block weights and the product of two Weyl operators

`BlockWeights` assigns strictly decreasing positive integers to the ordered
blocks. For a signed permutation $v$, let $a_i$ be the weight at $v(i)$
with the sign attached to the image of $i$. The function `value` evaluates
$a_i$, $a_i-a_j$ or $a_i+a_j$ according to the root label, with $i<j$ for
the pairs. `positive_iff` proves by the order and sign cases that this
value is positive exactly off the inversion set of $v$.

In the middle frame, use three cocharacters of a common maximal split
torus for the transported source, the middle and the pulled back target.
`RationalWeyl.BlockPairings` requires each relative root to have three
zero pairings or to evaluate as a fixed integral multiple of one block
label at the initial order, $v$ and $\sigma$, respectively. The three
choices of decreasing weights may differ. This accommodates both a root
and a double root.

When $v\to\sigma$ is a `MaximalMove`, `Pattern.between` proves positivity
in the middle from positivity at both ends. The first pairing forces the
multiplier to be positive and the last excludes the label from the final
inversion set, hence also from the middle inversion set. Negating all
three pairings gives the negative case. `BlockPairings.distance` then
applies `RelativeRoot.dynamicUnipotent_inf_le_of_positiveRoots` to the
cocharacters and their opposites to prove both radical inclusions.

`RationalWeyl.eq_comp` applies `RationalWeyl.calibrated` with these
inclusions. For the actual three lifts it proves
$J_w=\operatorname{Ind}(\mathrm{align})\circ J_b\circ J_a$ with the
representative discrepancy built into `LiftProduct.align`. It assumes
the specified cocharacters and root pairings, level and representative
data, three measured root parametrizations, smoothness and the three
integral formulas. It concerns the unnormalized operators.

This is a derived criterion for the reduction in AGIKMS,
arXiv:2410.13504v3, §1.7 pp. 23–24 and §2.3 p. 41.
