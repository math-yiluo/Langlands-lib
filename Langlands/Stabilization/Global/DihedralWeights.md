# Recovering the stable and endoscopic weights from the discrete form

`DihedralWeightsStatement` compares Arthur, *The Endoscopic Classification
of Representations*, §3.3, p. 143, (3.3.9)–(3.3.10), with the split
type (a) formula of Labesse and Langlands, *L-indistinguishability for
SL(2)*, pp. 762, 766, 773–775, especially Proposition 6.7. It is a
deduction from `DihedralComparisonStatement`, `DihedralReflectionStatement`
and `DihedralSelfTwistStatement`, supplied as hypotheses. It keeps the
ordinary quasisplit recursion and its level and class expansions at every
real radius $t\geq 0$.

Fix the pair $P$ of inverse characters over $c$ with `SoleFibre` support
at a level containing the exceptional places. Let $I,W$ be the invariant
and split stable class forms, and $T$ the family of lower stable class
forms. For the local lists in `PacketTest` assume `Separates` and an
expansion `Presents` of $I_c$ on all products with unknown natural
multiplicities $m(b)$. Here $b$ ranges over label tuples and $p_b(h)$ is
the product of their local traces on the local tests $h$.

`atProduct` keeps the lists and changes the test factors to $h$.
`RealProducts` requires one identification with the real special linear
group, with the graded general linear action of `RealSelfTwist`, and one
linear realization of the local test space closed under reflection in
$\operatorname{diag}(-1,1)$. For each product it requires `RealFactor`.
Thus the place is real, the stable orbital evaluations respect equality
of regular stable integrals there, and with other factors fixed the torus
orbital evaluations factor linearly through real transfer. Its Haar measures,
nonsquare parameter, additive character scale and pinning parameter can
depend on the product. These hypotheses concern the local actions and
geometric maps. The statement presupposes neither a value of $m$ nor the
character evaluations of $W$ and $T$.

## The two weights

`Pair.Weights` gives the coefficient $1/4$ and an involution $r$ on tuples
that changes only the specified local label and reverses the product sign
$\epsilon_b$. With $u$ the product of the tests $h$, `StableWeights` and
`TorusWeights` mean respectively
$$
 W_c(u)=\sum_b y_b p_b(h),\qquad
 T_{P.\mathrm{first}}(g)+T_{P.\mathrm{second}}(g)=\sum_b s_b p_b(h)
$$
for every product and, in the second assertion, every matching test $g$
on the indicated torus. Each expansion holds exactly for the indicated
coefficients
$$
 y_b=\tfrac12(m(b)+m(rb)),\qquad s_b=2(m(b)-m(rb)).
$$
The factor $2$ includes the contribution of both inverse characters.
No individual torus evaluation is recovered from their sum.

For determinant subgroup $\{1\}$ and index one the type (a) multiplicity
is $\mathbf 1_{\epsilon_b=1}$. Agreement with it at every tuple is
equivalent to the two expansions with $y_b=1/2$ and $s_b=2\epsilon_b$.
In particular $y_b+s_b/4$ agrees with the discrete coefficient, in the
normalization where the split stable term has been subtracted on the
left of the class identity.
