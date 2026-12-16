# A bound from descent by negative weights

Let $a,b$ be finite families of weights on a real vector space $E$. Write
$A(x)=\sum_i\max(a_i(x),0)$ and $P(x)=\sum_j\max(b_j(x),0)$. Suppose
$A+P$ is strictly positive away from zero and a permutation negates the
family $b$. Let $M$ be a nonempty set of real linear forms on $E$.

`exists_bounded` assumes the following descent condition. For $f\in M$,
whenever the excess $f-P/2$ is bounded above by $D(A+P)$ with $D>0$ and
equality holds at $x$ with $A(x)+P(x)=1$, there is a nonempty finite set
$T$ of indices with $b_i(x)<0$ for all $i\in T$ such that
$f+\sum_{i\in T} b_i$ belongs to $M$. Then there is some $f\in M$ with

$$
f(z)\le P(z)/2 \qquad\text{for every }z\in E.
$$

For the proof, $f-P/2-D(A+P)$ is positively homogeneous and additive
on each closed sign cone of the combined weights. By `positive_on_ray`,
its nonpositivity can be tested on the finite family of unit directions
`rays`. Thus a positive peak of the excess on these tests yields exactly
the bound and equality needed for descent. `Maximizer.shift` and
`Maximizer.strict` give a `PeakStep` on the tests. The differences of
scores belong to a finite set, since the subset of indices and the test
direction each have finitely many possibilities. Apply `exists_nonpositive`
to get a member with nonpositive excess on the tests and use the sign
cone argument once more at $D=0$.

This combines the internal geometric lemmas of `VoganWeightGauge`,
`VoganWeightStep` and `VoganWeightFinite`. The descent condition abstracts
the subset shifts of `VoganLieSubset` so the argument can be used with a
family closed under Weyl conjugation.
