# Derivatives of centered segment inductions

`PairDerivative` records the four one-step identities used to compute the
last display of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets*, arXiv:2410.13504v3, Theorem C.4.4,
pp. 175–176. Multiplicities lie in the positive cone on a set `U` of
irreducible labels over all ranks. `F` takes one Jacquet coefficient at
$\rho |\cdot|^x$ with $x>0$ and $\rho$ conjugate self-dual.

The hypotheses come from the segment calculation of $M^*$ on p. 165
and Theorem C.1.1, pp. 166–167. Let `A` induce by $\Delta([-x,x]_\rho)$.
The supercuspidal coefficient comes either from the inducing representation
on the smaller classical group or from just one segment endpoint. The high
endpoint supplies the desired twist directly, the low one by conjugate
duality. `L` and `R` induce by the segments after these two possible
single deletions. In each case only the opposite endpoint still contributes.
`B` induces by $\Delta([1-x,x-1]_\rho)$, with the empty segment acting as
the identity when $x=1/2$. This explains the four equations. Their
representation-theoretic realization, including the use of full orthogonal
groups as in Remark C.1.2, is an input.

`once` counts the two orders of removing the endpoints. `expansion`
iterates the identities by induction, with coefficients $1$, $n+2$ and
$(n+2)(n+1)$ according to the number of endpoints removed. If the entire
sum vanishes, positivity forces the last term to vanish. Assuming `B`
reflects zero, `zero_iff` thus lowers the vanishing order by two and also
proves the converse. At the preceding order `top` absorbs the two factors
into the factorial. `iterate` applies this to $l$ inducing segments,
requiring upper vanishing only on the final representation. Taking $n=0$
or $1$ gives the two parities in the formula for the divided derivative.
The packet induction identities and identification of the initial
multiplicity-two derivative are separate from this calculation.
