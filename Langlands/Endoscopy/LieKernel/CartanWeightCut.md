# Removing small positive weights

`CartanTruncation.weight_cut` gives the lattice estimate used in the
counting criterion. Let $L$ be an abelian group with a finite family of
integer weights $w_i$. For a threshold $N=b(n+1)$ we seek a short list
of shifts. For every $y\in L$ some shift $\delta$ on this list must
satisfy $w_i(y-\delta)\le0$ whenever $w_i(y)\le N$.

For each $i$ consider the vectors of negative parts
$(\max(0,-w_j(z)))_j$ for $z$ with $w_i(z)>0$. Dickson's lemma for a
finite product of copies of $\mathbb N$ gives finitely many minimal
vectors and a minimal vector below each vector of this set. Choose one
representative of every minimal vector. If $w_i(y)>0$, choose such a
representative $z$ whose negative parts are bounded by those of $y$.
Subtracting $z$ reduces the $i$-th weight and cannot increase the positive
part of any weight. This is `weight_steps`.

Apply this operation whenever $0<w_i(y)\le N$. Each step strictly
decreases

$$
\sum_j\min(N,\max(0,w_j(y))).
$$

The proof uses well-founded induction on this sum. Every originally small
weight stays at most $N$, so at termination it is nonpositive. The shift
is a sum of at most $rN$ representatives, where $r$ is the number of
weights. If the union of the representative sets has size $d$, the list
of sums with each multiplicity in $[0,rN]$ has at most
$(rN+1)^d\le(rb+1)^d(n+1)^d$ entries. The proof neither chooses a basis
of $L$ nor requires the weights to separate points.
