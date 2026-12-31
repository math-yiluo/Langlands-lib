# Principal preimages under a change of ordered twist

This internal criterion supplies the principal links in
[LocalAubertLinkedTwists](LocalAubertLinkedTwists.md) for the choices of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §1.6 and
Remark 1.6.1 (pp. 21–22), as used in the calculation of Theorem 5.4.1
(pp. 102–103).

## One side

Let $p$ be the changed side and $q$ the original side of the same multiset.
`Side.TwistRows` uses the determinant character $\eta_q\eta_p^{-1}$ on the
GL group for $p$. The [twist transport](PrincipalTwist.md) includes the
matrix chart, measure-preserving group identification, representation
equivalence, compatibility with the automorphisms and a normalization test
for the extensions. Both principal matching predicates must be presented
by measured orbital rows. Each row $R$ at $p$ has a partner $S$ at $q$ and
a unit $c_R$ with the [orbit and factor comparison](PrincipalOrbitTwist.md).

`Stable` asks for the stable sum on the changed connected test at $R$ to
equal $c_R$ times that on the original test at $S$. Given a principal
preimage for the original test, `send_matches` pulls it back and weights it
by the determinant character. The orbital comparison gives the new GL sum
as $c_R$ times the original GL sum. Applying original matching at $S$ and
then `Stable` proves matching at $R$. This works for every changed row.
The normalized trace comparison `TwistTransport.character_eq` now gives the
equality of extended traces required by `link`.

## Ordered pair

`Atlas.TwistComparison` fixes the two transports and an original chart on
the atlas. Every changed normalized match must have an original normalized
match against the same supported full test. The original pair must admit
principal preimages on the installed table and satisfy the stable sum
comparisons separately on both sides. `linked` applies the one-sided
argument twice, retaining the order of the factors. `ordered` then uses the
original tempered identities through the weak degree bound and the endpoint
comparison to prove the changed chart's ordered identity. For use at a
changed entry of `LinkedTwists` the changed chart must also be on the
installed atlas. The existence of these chart and orbital data remains a
hypothesis.
