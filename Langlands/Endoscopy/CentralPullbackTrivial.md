# Rational quotient operators for the trivial central subgroup

`Langlands.Endoscopy.RationalPullback.Central.trivialCenter` proves
[`TrivialStatement`](CentralPullbackStatement.md#trivialstatement) directly
from the [section formulas](CentralPullback.md). Take $A=\{1\}$ and write
$Y=\Gamma\backslash G$. In `identitySection` both the projection and the
representative map are the identity on $Y$, and the central coordinate is
always $1$. Thus the phase is $\chi(1)=1$ everywhere.

Every left $\Gamma$-invariant function $\phi$ satisfies `TransformsBy`
since each $z\in A$ equals $1$. Restriction gives the descent $\bar\phi$
itself, so `Represents` is equivalent to $\bar\phi=v$ almost everywhere
for the specified measure $\nu$ on $Y$.

Suppose $R,T$ satisfy `Realizes`. Write $R_0$ for `quotientRightRegular`
and $I_\theta$ for `twistOperator`. Since the phase is one, the first
formula in `Realizes` gives $R(x)v(q)=v(qx)$ almost everywhere. By
`quotientRightRegular_coeFn` the same formula holds for $R_0(x)v$,
so `Lp.ext` gives $R(x)v=R_0(x)v$.

## The weight and the order of composition

Let $\bar\omega$ be `quotientUnitaryWeight`, and put
$t_a(q)=\bar\theta^{-1}(qa)$ for the automorphism $\bar\theta$ induced
on $Y$. The local comparison in the proof takes any $w\in L^2(Y,\nu)$
with $w=\bar\omega v$ almost everywhere. For every $d\in\Gamma$ it gives

$$T_d(a)v=R_0(a)(I_\theta w).$$

Indeed, pull the equality for $w$ back along $\bar\theta^{-1}$ and apply
`twistOperator_coeFn`. Pull the resulting equality back along $q\mapsto qa$
and apply `quotientRightRegular_coeFn`. Each map preserves $\nu$ by
hypothesis, so `ae_eq_comp` justifies both substitutions. The result is

$$[R_0(a)(I_\theta w)](q)=\bar\omega(t_a(q))v(t_a(q))
\quad\text{for }\nu\text{-almost every }q.$$

This is the second formula in `Realizes` after removing the phase from
`multiplier`. Another application of `Lp.ext` proves the comparison.

When $\omega=1$, quotient induction gives $\bar\omega(\Gamma g)=1$ for
every $g$, so $w=v$ works for the given measurable structure. When $Y$
has its Borel structure and $\omega$ is continuous, take
$w=M_\omega v$ with $M_\omega$ given by `quotientCharacterMultiplier`.
Its evaluation lemma `quotientCharacterMultiplier_coeFn` supplies the
required equality for $w$. Thus the full operator is
$R_0(a)I_\theta M_\omega$, with the character evaluated at the same point
as the input vector. Both conclusions concern any supplied realization.
