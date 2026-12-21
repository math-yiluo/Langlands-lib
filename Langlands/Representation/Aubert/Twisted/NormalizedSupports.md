# Exchanged supports for Haar-normalized induction

This is the normalization step for the two alternatives in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Appendix B, Proposition B.3.2(2b). It uses `General.normalizedInductionFunctor` both
in the full group and in the open subgroup.

`Parabolic K M` records $P=MU$ in $G$ and the corresponding decomposition of
$P\cap K$ in $K$, with $U$ closed and contained in $K$. The name refers to the
application. The results only require these decompositions. For $p\in P\cap K$,
the connected projection $m$ satisfies $m^{-1}p\in U$, which identifies it with
the full Levi projection. `leviIntersection` changes coordinates between $M\cap K$
as a subgroup of $K$ and as a subgroup of $M$.

`Parabolic.half` compares the positive half-moduli on $P\cap K$. Indeed $K$ is
closed, and `closedNormalizerCharacter_subgroupOf` compares the normalizer actions on
the same radical viewed in the two ambient groups. Taking the positive square root
and embedding in the complex units gives the required equality even if $P$ meets
both components. Thus `inducing₀` expresses the connected inducing representation
using the restricted full normalization.

Let $D$ specify the two cosets of $K$ with involution $\epsilon$.
If $\epsilon\in M$, `levi` gives the two cosets in $M$. Given a support model of the
Levi representation on restriction, `inducedPair` applies `leviPair` and
`CoefficientPair.induced` with the preceding identification. Its first summand is
`ind₀`, normalized induction of the first coefficient on the connected Levi.
If $M\le K$, then $P\le K$ by decomposition. In this case `inducedInside` takes the
original coefficient in connected coordinates, identifies the inducing representation
by the same half-modulus and projection calculation, and uses extension by zero.
Its first summand is `indFirst`.
