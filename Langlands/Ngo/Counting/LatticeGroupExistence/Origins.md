# Frobenius-equivariant origins modulo a lattice

`existsOrigins` is the group-theoretic step behind the product model. Write
$M$ for the group of geometric points, $c:M\to A$ for the component
projection, $i:N\to M$ for the inclusion of the neutral points, and $L$ for
the lattice. The argument assumes $c$ surjective, $i$ injective with image
$\ker c$, and $\ker c$ torsion. Since $L$ is torsion-free,
`disjoint_lattice` proves $L\cap\ker c=1$.

Let $B=A/c(L)$ and $b:M\to B$ be the composite. The finite-index condition
makes $B$ finite. The Frobenius automorphism $\sigma$ of $M$ respects the
component projection and preserves $L$. It induces operators on $M/L$ and $B$
intertwined by the projection $t:M/L\to B$. Periodicity of all elements of
$M$ passes to $B$.

## Lifting a cycle

Suppose $b(x)$ is fixed by $\sigma^n$ with $n>0$. Put
$y=\sigma^n(x)/x$. Then $b(y)=1$, so choose $l\in L$ with $c(l)=c(y)$.
Apply the Lang hypothesis on the neutral points to obtain $h\in\ker c$ with

$$ \frac{h}{\sigma^n(h)}=\frac{y}{l}. $$

Now $b(xh)=b(x)$ and $\sigma^n(xh)/(xh)=l$. Thus the class of $xh$ in $M/L$
is a lift fixed by the required power. `sectionOfCycles` chooses such a lift
at the start of each cycle for its minimal period and propagates it by
iteration. Periodicity on both sides makes the resulting section
$s:B\to M/L$ equivariant even at the return to the starting point.

## The full set of origins

Take $P$ to consist of the $x\in M$ whose class modulo $L$ is $s(b(x))$.
It is stable under Frobenius. The map $P\to B$ is onto because every class
$s(z)$ has representatives, and its fibres are exactly the $L$-orbits.

Multiplication $P\times N\to M$ is injective. Two origins of the same
component differ by an element of $L\cap\ker c$, hence coincide, and $i$ is
injective. For surjectivity, given $x\in M$, first choose $p\in P$ over
$b(x)$. Now $c(x/p)$ belongs to $c(L)$. Translate $p$ by a corresponding
lattice element to obtain $p'$ with $x/p'\in i(N)$. This gives the required
decomposition. `Origins` records these properties for passage to schemes.
