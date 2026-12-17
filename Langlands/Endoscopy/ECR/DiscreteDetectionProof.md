# Detecting positive cuspidal rank on the discrete locus

`Langlands.Endoscopy.ECR.discreteDetection` proves the published
[`DiscreteDetectionStatement`](DiscreteDetection.md) for arbitrary `J`, `allows`,
`rank` and `tests`. Fix an allowed discrete occurrence $X$ of positive rank.
Given a first cuspidal Jacquet constituent and the comparisons for the chosen
tests, at least one lowering or removal test is nonzero at the old packet label.
This supplies the implication used by `TemperedSystem.detect`.

The argument follows the proof of Corollary C.4.5 on p. 176 of Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, [*Local intertwining relations and co-tempered
A-packets of classical groups*](https://arxiv.org/abs/2410.13504v3)
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The first-constituent hypothesis relates the supplied rank to Jacquet
multiplicities. `CuspidalJacquet.Comparisons` supplies the representation-theoretic
inputs, including the tempered inequalities of Theorem C.1.3 (p. 167) and the
missing-block implication of Theorem C.4.3 (p. 174). The proof does not identify
rank zero with supercuspidality.

## The first constituent

Write $\pi$ for `J.source X`. By `HasFirst` there are $\rho,x,\sigma$ with
positive Jacquet multiplicity at $(\rho|\det|^x,\sigma)$. This multiplicity,
cast into $\mathbb C$, is precisely the coefficient at $\sigma$ of
`J.derivative X ρ x` by selection of the general linear factor as in
Definition C.2.1 (p. 167). Thus `CuspidalJacquet.derivative_ne_zero` gives a
nonzero derivative. The `tempered` inequality and `central_twist` give
$0\leq (\deg\rho)x$. Since the degree is positive, $x\geq 0$.

## Why the exponent cannot be zero

`CuspidalJacquet.Comparisons.derivative_zero_of_discrete` proves vanishing at
zero independently of the rank. If the derivative were nonzero, `lift` would
supply a residual label $\sigma'$ for which both the Jacquet multiplicity at
$(\rho,\sigma')$ and the multiplicity of $\pi$ in $\rho\rtimes\sigma'$ are
positive. For every Jacquet constituent $(\tau,\delta)$ of $\sigma'$, `coarsen`
gives a constituent $(\upsilon,\delta)$ of $\pi$ with central exponent

$$
s(\upsilon)=(\deg\rho)\,0+s(\tau)=s(\tau).
$$

Hence `tempered` gives $s(\tau)\geq 0$ throughout, proving `J.Casselman σ'`.
Now `induction` places the two length-one blocks with bases $b$ and
${}^cb^\vee$ in `X.jordanMultiset`, where $b$ is `J.base ρ`.

`SignOccurrence.Discrete.no_length_one_pair` excludes this inclusion **with
multiplicity**. The paired part vanishes by discreteness, so `Catalog.expand`
leaves just the good indices. Each contributes its single base by
`WeilArthurBlock.baseSupport_eq`. Thus `jordanMultiset_of_bad_eq_zero` writes
the multiset as the image of the good indices under $j\mapsto (b_j,n_j)$,
where $b_j$ and $n_j$ are the base and length at $j$.
Choose an index $j$ for $(b,1)$ and cancel that occurrence. The other block
must come from an index $k$ in the remaining multiset, so $k\ne j$. But the
good base at $j$ is conjugate-self-dual by `X.blocks.fixed`. The two indices
therefore have equal bases and equal lengths, contradicting `Distinct`.

## Finding a test at the exact length

The nonzero derivative now has $x>0$. By `support` there is a block $(b,n)$
and an integer $0\leq t<n$ with $2x=n-1-2t$. The membership lemma
`mem_jordanMultiset_of_bad_eq_zero` gives a good index for this block, proving
that $b$ is conjugate-self-dual. A weight can lie inside its string, so the
required length may be smaller than $n$. Positivity gives $2t+1<n$, which
justifies natural subtraction and yields

$$
m=n-2t\geq 2,\qquad 2x+1=m.
$$

If $(b,m)$ were absent, `missing` would force the derivative to vanish.
Applying the membership lemma again gives a good index $k$ of this exact
length and base. For $m>2$ use `lower` at $k$, and for $m=2$ use `remove`.
In either case `Computes` identifies the derivative with the packet test
extended by zero along the target label embedding. Extension sends zero to
zero, so `CuspidalJacquet.ne_zero_of_computes` proves that the test itself
is nonzero. These cases give the two alternatives of `DerivativeTests.Positive`.
