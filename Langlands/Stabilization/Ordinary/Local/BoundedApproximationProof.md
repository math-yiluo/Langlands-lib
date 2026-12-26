# Bounded weak approximation by simultaneous translates

`boundedApproximation` proves `BoundedApproximationStatement`. This is a direct proof of the arithmetic density needed for a field factor in Arthur, *A stable trace formula III*, §8, Lemma 8.2, pp. 126–127.

## Enlarging the finite set

For a finite place $v$ put $p_v=\operatorname{char}(\mathcal O_K/v)$. Multiply the $p_v$ for $v\in S$ to obtain $m$, taking $m=1$ for the empty product. Enlarge $S$ to the set $T$ of all primes above the divisors of $m$. This is the finite set of prime divisors of $(m)$.

Density at $T$ implies density at $S$. Extend each target by ones, intersect the dense set at $T$ with the open condition that all added components be integral units, and project back to the original coordinates. This is `shrink`.

## Constructing the approximants

Ordinary weak approximation (`IdeleDensity.denseRange_localDiagonal`) reduces the problem at $T$ to approximating the diagonal of any $a\in K^\times$. By `primitiveTranslate`, write $a=x/y$ for integral $x,y$ such that away from a fixed finite exceptional set every prime of composite norm avoids both $b x+c$ and $b y+c$ whenever $b,c\in\mathbb Z$ and $b$ is a unit at that prime. Add the finitely many primes of prime norm outside $U$ to the exceptions.

Let $n$ be $m+1$ times the product of the residue characteristics of the exceptional places outside $T$. Then $n>m$, $\gcd(m,n)=1$, and we may use the ratios
$$
 a_k=\frac{n^k x+m^k}{n^k y+m^k}.
$$
In Lean a zero ratio is replaced by one to obtain an everywhere defined sequence of units. At every archimedean place and every place in $T$ we have $|m/n|<1$, so after division by $n^k$ the ratio tends to $x/y$. In particular it is eventually nonzero. The embedding of units into each completion gives convergence in the multiplicative group.

At $v\notin T\cup U$, the numerator and denominator are units for every $k>0$. If $p_v$ divides $n$, they both reduce to $m^k\ne 0$ in the residue field. Otherwise $v$ is outside the exceptional set and has composite norm, so the simultaneous translate property applies. Thus the sequence lies eventually in the required diagonal image, proving the first density assertion.

## The Galois step

For $K/E/F$, pull back cofinite conditions on places twice using finiteness of the primes over each prime. A prime of prime norm in $K$ lies over one of prime norm in $E$ by the norm formula for inertia degree. In $E/F$ the same formula forces residue degree one. Exclude ramification and the two given finite sets. Galois invariance then gives ramification index and residue degree one at every prime over the same place of $F$. This proves the complete splitting condition and allows application of the first assertion.
