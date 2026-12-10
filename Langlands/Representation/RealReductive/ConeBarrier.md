# A polynomial barrier for bounded symmetric increments

For a real linear coordinate \(t\), a linear transverse coordinate \(y\),
and a cutoff \(L\), the quadratic defining function is
\(q(X)=(t(X)-L)_+^2-\|y(X)\|^2\). The barrier is \(q_+^{m+2}\). Positivity
of \(q\) confines \(X\) to \(t(X)>L\) and \(\|y(X)\|<t(X)-L\).

The increment inequalities expand the squared norm and bound the
one-sided square below by its tangent. An increment \(u\) with
\(t(u)\ge\delta>0\) and \(\|y(u)\|\le\delta/2\) increases \(q\) by at
least \(\delta(t(X)-L)\). Bernoulli's inequality controls a tangent bound
for the positive-part power. On increasing steps the first three terms
of the binomial expansion give a quadratic improvement.

The theorem `exists_barrier_submean` uses a bounded continuous increment
map \(u\) and a nonnegative weight of integral one. Its average pairs
\(u\) with \(-u\). A set of positive weighted mass satisfies the increasing
step conditions uniformly. When \(q\) is large, the paired linear terms
cancel, and the quadratic improvement on that set covers the bounded
loss in \(q\). When \(q\) is small, the increasing steps alone give at
least twice the barrier for sufficiently large \(m\). The resulting
relative gain is at least \((1+t(X))^{-2}\) wherever the barrier is positive.
