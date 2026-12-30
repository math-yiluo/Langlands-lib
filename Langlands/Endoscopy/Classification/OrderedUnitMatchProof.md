# Realizing the ordered unit tensor

`Langlands.Endoscopy.Classification.orderedUnitMatch` proves
[OrderedUnitMatchStatement](OrderedUnitMatch.md).

Choose a nonnorm and compatible quotient measures using
[`exists_padicTransfer`](../EllipticSL2/PadicTransfer.md). The constant
function $k=1$ is a Schwartz–Bruhat test on the compact torus, and is
invariant under inversion. The [image theorem](../EllipticSL2/NonarchimedeanImage.md)
`range_padicTransfer` therefore gives a preimage $\varphi$. Linearity
and evaluation of $k$ at the identity rule out $\varphi=0$. The transfer
characterization gives the equation for $k$, hence also for the ordered
tensor of one on the point with $k$. Applying any proposed implication
to the empty relation to these tests gives a contradiction.

For a regular witness take `cayley d 1`. Its imaginary coefficient
$2/(1-d)$ is nonzero in characteristic zero since $d$ is nonsquare.
By `transfers_iff_difference` a zero orbital difference there would
make $k$ vanish there, contradicting $k=1$.

For the table application, `connected_one` takes the characteristic
function of a compact identity subgroup. The subgroup is open and
closed, so this gives a locally constant compactly supported test on the
whole group, vanishing outside the subgroup. Compactness follows on the
positive side from finiteness and on the negative side from the torus
homeomorphism. Their tensor is one on the indicated product. Pulling
$\varphi$ back by $\alpha^{-1}$ gives the desired table test, whose
support condition holds because the group is symplectic. Substituting
the two function identities proves $M$ on these tests. An implication
to an empty `E.Matches` would now give a contradiction on this same pair.
