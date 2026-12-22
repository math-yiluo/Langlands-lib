# Uniform spanning from a packing neighborhood

Let $Y$ be a locally compact Hausdorff abelian group with Haar measure $\mu$.
`HasLargeSetDifferences μ L` says every compact set of measure greater than
one contains two points with difference in $L$. The motivating example is
the set of nonzero points of a lattice of covolume one, by Blichfeldt's
theorem (`exists_pair_mem_lattice_not_disjoint_vadd`).

Let $p$ be a continuous additive projection to a finite dimensional real
normed space $E$ with continuous section $s$. Fix a neighborhood $W$ of
zero. `exists_compact_spanning_differences` gives a single compact set $C$
for which $p(C\cap L)$ spans $E$ whenever $L$ has the large-set difference
property and misses $W-W$.

Choose a compact neighborhood $V\subseteq W$ with projected norms less than
$1/4$, and $n$ such that $n\mu(V)>1$. Let $K$ contain all translates of $V$
by $s(iv)$ for $0\le i<n$ and $v$ in the closed unit ball. This union is
compact. Set $C=K-K$. If the span were proper, Riesz's lemma would give a
unit vector $v$ at distance at least $1/2$ from it. For this $v$, a
difference between distinct translates projects outside the span. Indeed,
the projected difference has the form $(i-j)v+w$ with $\|w\|<1/2$, and
$|i-j|\ge 1$. Thus the translates are disjoint. Their union has measure
greater than one, forcing a difference in $L$. Such a difference would have
to come from a single translate and so would belong to $W-W$, a contradiction.
