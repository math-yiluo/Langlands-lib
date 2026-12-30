# Counting contributing double cosets by subgroup mass

`CartanTruncation.counting` proves `CartanCountingStatement` using
`CartanWeightCut` and `CartanPacking`. Use the notation of the statement.
Let $J=K\cap T$, viewed as a compact open subgroup of $T$, and let
$v=dt(J)>0$.

At level $n$ let $\Delta$ be the finite list from `weight_cut`, with
$|\Delta|\le A(n+1)^d$. For a prescribed compact set $C$ use `cutoff` on
the enlarged compact set

$$
C\cup K\cup R a(\Delta) W\cup W R.
$$

It produces the required $D,m$ and compact sets $U,V$ in $T$ with
$U J\subseteq V$ and $dt(V)\le2m$. Whenever the two outer factors
belong to the enlarged compact set and their product around $t\in T$
belongs to $D$, we have $t\in U$.

Take $g=u a(y) v'$ in $D\cap X_n$ as in the geometric hypothesis.
For some $\delta\in\Delta$, the parameter $z=y-\delta$ has nonpositive
weights at all indices where $w_i(y)\le b(n+1)$. Hence
$a(z)=p t q$ with $p,q\in W$ and $t\in T$. The identity

$$
g=(u a(\delta)p)t(q v')
$$

puts $t$ in $U$. By `pack`, we can cover $U$ by left cosets of $J$ with
representatives in a set $s$ of size at most $2m/v$. Consequently
$a(z)\in W s (K W)$. By `enlarge` and `extract`, the possible $z$ lie in
a set $Y$ of size at most $B|s|$ for a constant $B$ depending only on
$K,W$. Now $g$ belongs to $R a(\Delta+Y) R$. Applying `enlarge` again
covers this set by at most $E|\Delta||Y|$ double cosets for a constant
$E$ depending only on $K,R$. Thus $(2EAB/v+1)(n+1)^d m$ is a bound
with positive coefficient, uniform in $C$ and $\epsilon$.
