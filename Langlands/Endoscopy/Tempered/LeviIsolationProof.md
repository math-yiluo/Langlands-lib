# Isolating the archimedean coefficients

`Langlands.Endoscopy.Tempered.leviIsolation` proves
[`LeviIsolationStatement`](LeviIsolationStatement.md). Write $H_x$ for
`D.value x`, $b_{v,i}$ for the labels and $T_{v,i}$ for the local traces.
Suppose $\sum_x a_x H_x=0$ as functions on decomposable tests. We show that
every $a_x$ vanishes.

## Extracting one coefficient at a time

Fix a tuple of members $j=(j_v)_v$. For a set $S$ of places, define

$$
 F_v^S(x,t)=
 \begin{cases}
 b_{v,j_v}(x) & v\in S,\\
 \sum_i b_{v,i}(x)T_{v,i}(t_v) & v\notin S.
 \end{cases}
$$

The helper `coefficient` proves by induction on $S$ that
$\sum_x a_x\prod_v F_v^S(x,t)=0$ for every test tuple $t$. The empty set
gives the original relation evaluated at $t$.

For $v\notin S$, fix the other tests and put
$B_x=a_x\prod_{w\ne v}F_w^S(x,t)$. Replacing $t_v$ by an arbitrary $z$
leaves $B_x$ unchanged. Expanding the factor at $v$ and interchanging the
finite sums gives

$$
 \sum_i \left(\sum_x B_x b_{v,i}(x)\right)T_{v,i}(z)=0
 \qquad\text{for all }z\in Y_v.
$$

By local linear independence, the coefficient at $i=j_v$ vanishes.
This is precisely the relation for $S\cup\{v\}$. Once $S$ contains every
place, choose any test tuple using the nonemptiness of the $Y_v$. All
test variables have dropped out, leaving

$$\sum_x a_x \prod_v b_{v,j_v}(x)=0.$$

## Using the combined pairing

Write $q_x=\mathrm{coord}(x)$. For each $\xi\in\Lambda$, `Covers` gives
a tuple $j$ and a scalar $c\ne 0$ with $\prod_v b_{v,j_v}(x)=c q_x(\xi)$
for every $x$. Both choices may depend on $\xi$. Since $c$ is common to
all $x$, cancellation gives $\sum_x a_x q_x(\xi)=0$ for every $\xi$.
Injectivity of `coord` lets us restrict Dedekind's independence theorem
`linearIndependent_monoidHom` to the family $(q_x)_x$. Thus $a_x=0$ for
every $x$.
