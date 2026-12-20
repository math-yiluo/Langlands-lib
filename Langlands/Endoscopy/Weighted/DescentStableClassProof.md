# Descent on the rational points of a geometric class

`Langlands.Endoscopy.Weighted.descentStableClassStatement_holds` proves
[`DescentStableClassStatement`](DescentStableClass.md) at all six universe
levels. Write $\delta_0=\exp(Z_0)\eta$ and $O=N\cdot Z_0$. The proof first
characterizes the $\Gamma$-fixed points of the geometric $M$-class of
$\delta_0$. It then applies
[`descentParametrizationStatement_holds`](DescentParametrizationProof.md)
to that locus. Neither $Z_0$ nor $\delta_0$ needs to be rational.

## From a rational conjugate to a descent point

Use right conjugation $p^g=g^{-1}pg$ as in `B.conj g p`. Compatibility with
both translations gives $\sigma(p^g)=\sigma(p)^{\sigma(g)}$. For $Z\in V$,
`descent_conj_exp` gives
$$
 (\exp(Z)p)^g=\exp(g^{-1}\cdot Z)\,p^g.
$$
In particular $\exp(n\cdot Z_0)\eta=\delta_0^{n^{-1}}$ for $n\in N$,
since $N\le I$ and $I$ fixes $\eta$. Also, if $c\in I$ centralizes
$\delta_0$, then $\exp(c^{-1}\cdot Z_0)\eta=\exp(Z_0)\eta$. Cancel $\eta$
using the injectivity of $u\mapsto u\eta$. Both arguments lie in the
$G$-stable set $V$, so injectivity of $\exp$ there gives
$c^{-1}\cdot Z_0=Z_0$.

Suppose $\delta=\delta_0^g$ is rational with $g\in M$. For each
$\sigma\in\Gamma$ choose $n\in N$ with $\sigma(Z_0)=n\cdot Z_0$.
Equivariance of $\exp$ and rationality of $\eta$ give
$$
 \delta_0^g=\sigma(\delta)=\delta_0^{n^{-1}\sigma(g)}.
$$
Conjugating by $g^{-1}$ shows that $c=n^{-1}\sigma(g)g^{-1}$ centralizes
$\delta_0$. It lies in $M$ by $\Gamma$-stability of $M$, hence in $I$ by
strong regularity. For $y=g^{-1}$ and $Z=y\cdot Z_0$, this gives both
$$
 \sigma(y)^{-1}y=nc\in I,\qquad
 \sigma(Z)=(\sigma(g)^{-1}n)\cdot Z_0=(g^{-1}c^{-1})\cdot Z_0=Z.
$$
Thus $y\in Y_\eta$ and $Z$ belongs to `transportedClass Γ O y`, since
$y^{-1}\cdot Z=Z_0\in O$. The conjugation formula gives
$\delta=\exp(Z)y\eta y^{-1}$.

## From a descent point to a rational conjugate

Take $y\in Y_\eta$ and a rational $Z$ with $y^{-1}\cdot Z=n\cdot Z_0$
for some $n\in N$. Then $Z=(yn)\cdot Z_0\in V$, so $\exp(Z)$ is rational.
For each $\sigma$, write $\sigma(y)^{-1}=a y^{-1}$ with
$a=\sigma(y)^{-1}y\in I$. As $a$ fixes $\eta$, the point $y\eta y^{-1}$
is also rational. Finally $n$ fixes $\eta$, so
$$
 \exp(Z)y\eta y^{-1}=\delta_0^{(yn)^{-1}},\qquad (yn)^{-1}\in M.
$$
This proves the reverse inclusion and completes the first conclusion.

## Applying the parametrization

The orbit $O$ lies in $V$ by $G$-stability. The element $m'm^{-1}\in N$
sends $m\cdot Z_0$ to $m'\cdot Z_0$ for $m,m'\in N$. To check that $I$
preserves $O$, `MulAction.le_stabilizer_iff_smul_le` reduces inclusion in
the setwise stabilizer to preservation of membership. Both $C$ and $N$
preserve membership, by triviality of the $C$-action and closure of $N$
under multiplication. Their join therefore stabilizes $O$, as does $I$.

If $c\in M$ centralizes $\exp(n\cdot Z_0)\eta$ for $n\in N$, then
$n^{-1}cn\in M$ centralizes $\delta_0$ and hence lies in $I$. Cancelling
$n^{-1}$ and $n$ in the subgroup gives $c\in I$. This transports strong
regularity to every point of $O$.

These facts and the locus equivalence supply the remaining hypotheses of
`DescentParametrizationStatement`. Its proof gives the `DescentFamily`
properties, the equality of the centralizer and Lie stabilizer inside each
rational conjugate of $N$, membership of every family member in the locus,
and coverage of the locus up to rational $M$-conjugacy.

## Relation to Waldspurger

In *À propos du lemme fondamental pondéré tordu*, §5.4, p. 152, distinct
members of the family may be $M(F)$-conjugate. The separation property
uses the smaller group $j(R)\cap t(y)Nt(y)^{-1}$ within a fixed component.
The lemma in *L'endoscopie tordue n'est pas si tordue*, §3.8, pp. 36–38,
uses endoscopic diagrams to describe the matching class. Here the geometric
class is specified by $\delta_0$, and the proof above uses the centralizer
hypothesis to recover the descent parameters directly. The
[statement page](DescentStableClass.md#source-and-application) gives the
source editions and the interpretation of the hypotheses.
