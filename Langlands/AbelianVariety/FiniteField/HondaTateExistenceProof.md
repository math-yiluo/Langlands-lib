# Realizing an integral Weil number over the prescribed finite field

Write $\# k=p^a$. Choose a CM field $L$, an embedding $σ:L\to\mathbb C$
and $x\in L$ with $σ(x)=α$ so that every residue degree over $p$ is divisible
by $a$. Integrality descends through $σ$, and the weight condition gives
$x\bar x=p^a$.

`weilCMCounts` gives multiplicities $n_w$ whose sum with their conjugates
is $e_w f_w$. Choose an identification of $\mathbb C$ with an algebraic
closure of $\mathbb Q_p$. By `harrisPrimeCard` the sum is the number of
embeddings over $w$, so `cmTypeCounts` gives a CM type with these counts.
For this type the reduction formula provides a Weil number $π$ for $p^b$.
The local comparison in `weilCMCounts` identifies the valuations of $x^b$
and $π^a$ over $p$. Hence `weilPowerComparison` gives a positive integer
$d$ with $x^{bd}=π^{ad}$.

Apply the field extension conclusion of CM reduction at $m=ad$. It supplies
an abelian variety $B$ over a field $K$ of cardinality $p^{b(ad)}$ with
Frobenius minimal polynomial the rational minimal polynomial of $π^{ad}$.
Since $b(ad)=a(bd)$, the degrees of the finite fields over the prime field
allow an embedding of the given $k$ into $K$. Comparing cardinalities gives
$[K:k]=bd$ for this algebra structure.

The Frobenius minimal polynomial obtained by restriction of scalars to $k$
is the polynomial for $B$ evaluated at $X^{bd}$. It vanishes at $α$ since
$α^{bd}=σ(π^{ad})$ and the rational minimal polynomial is preserved by $σ$.
Finally `simpleFrobeniusFactor` gives a simple abelian variety over $k$ with
Frobenius minimal polynomial equal to that of $α$.
