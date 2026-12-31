# Detecting a nonzero test operator by separation at the identity

`heckeNonzero` proves `HeckeNonzeroStatement`. The outside unit of the
product datum supplies a symmetric test $p$ with $p(1)=1$. Triviality of
the central subgroup makes its support relatively compact. For a nonzero
vector $v$ form the real matrix coefficient
$$
w(g)=\operatorname{Re}\langle v,p(g)\pi(g)v\rangle.
$$
It is continuous, compactly supported and strictly positive at the identity.

Continuous real multipliers of the test space form a real algebra. For each
point of the compact set $\operatorname{tsupp}(w)\cap\{w\le 0\}$, subtract
the value at the identity from a separating multiplier and rescale to take
the value two at the point. The open sets where the squares exceed one
cover this compact set. For a finite subcover let $t$ be the sum of the
corresponding squares. Thus $t(1)=0$ and $t>1$ on the set. Choose an upper
bound $L$ of $t$ on $\operatorname{tsupp}(w)$. Then
$$
b=1+(1-t)/(1+|L|)
$$
is a multiplier greater than one at the identity, nonnegative on the
support of $w$ and at most one wherever $w<0$.

Bernoulli's inequality on $b>1$, and $0\le b^n\le 1$ elsewhere on the
support, give
$$
b^n w\ \ge\ n\max(b-1,0)w-|w|.
$$
The coefficient of $n$ on the right is nonnegative and positive at the
identity, so its integral is positive by positivity of Haar measure on
nonempty open sets. For some natural number $n$ the integral on the left
is therefore positive. Passing the real inner product through the Bochner
integral identifies this integral with the real matrix coefficient of the
operator of the symmetric test $b^n p$ at $v$. This operator is nonzero.
