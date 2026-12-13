# Extension of series and weights fixing a chosen exponent

For a prime $p$ and a field extension $K/k$, `CartierSeries.extendSeries`
maps $C(p,k)$ into $C(p,K)$ by applying the field inclusion to each
coefficient (`coeff_extendSeries`). Given a $k$-algebra structure on the
target compatible with the tower through $K$, this is a $k$-algebra map.
Indeed, comparing coefficients of constant series proves compatibility with
the given scalar map.

## Roots for the norm identities

Let $k$ and $K$ have characteristic $p$, with $K$ perfect and algebraically
closed. The lemma `exists_norm_roots` supplies weights for the exponents
appearing in `HasTrivialPointNorms`. It uses the two fields separately.
Suppose $0<s<p$, $s\in\mathbb Z[1/p]$, and $s\ne p^{-i}$ for every
natural number $i$. There is an integer $d$ invertible in $k$ and a family
of sequences $r_i(j)\in K$ for $0\le i<d$, $j\ge 0$, such that

* $r_i(j+1)^p=r_i(j)$,
* the weight `Weight.ofRoots` of each sequence has value $1$ at $s$,
* for each $j$, the sum of the Teichmüller lifts of the $r_i(j)$ is zero in
  $W(K)$.

Write $sp^n=m$ with $m$ a positive integer. Some prime $d\ne p$ divides
$m$. Otherwise prime factorization gives $m=p^t$, and the upper bound on $s$
forces $t\le n$, contrary to the exclusion of $p^{-(n-t)}$. The prime $d$
is nonzero in both fields. Choose a primitive $d$-th root $\zeta\in K$,
let $z_j$ be its image under the $j$-fold inverse Frobenius, and take
$r_i(j)=z_j^i$. Each $z_j$ still has order $d$. Thus $r_i(n)^m=1$, which
is the value at $s$ by `Weight.ofRoots_val`. The Teichmüller map is
multiplicative and injective by its zeroth coefficient, so it preserves the
order of $z_j$. Summing its powers in the domain $W(K)$ gives zero by the
geometric sum formula for a primitive root of order greater than one.
