# A real Weyl twist and its norm

These lemmas supply the real case of a cochain construction for the proof of
Kaletha's Theorem 4.11. We want to split two-cocycles with values in the
points of a torus after twisting the action on its cocharacters. Write
$\Gamma=\{1,s\}$ with $s$ complex conjugation, and use additive notation
for $K^\times\otimes N$, where $K$ is a separable closure of the base field.

For a reduced root datum with coroots spanning $N$ over $\mathbb Z$,
`negative_twist` modifies an automorphism $r$ with $r^2=1$ by a Weyl group
element. Choose a base. The based representative $a$ of the Weyl coset of
$r(-1)$ has square one, since negation is central and the based projection
is multiplicative. Then $a(-1)$ belongs to the coset of $r$, still has
square one and acts by a negative permutation on the simple coroots.
Linear independence and the spanning hypothesis make them an integral basis.

`real_norm` uses such a basis to compute the norm map. In coordinates the
twisted action at $s$ is $x_i\mapsto -\overline{x_{p(i)}}$, with $p^2=1$.
An invariant tuple $x$ has the form $y+sy$. On a pair of exchanged indices
we set one coordinate of $y$ to the corresponding coordinate of $x$ and the
other to zero. At a fixed index the equation is Hilbert 90, supplied by
`AnisotropicTorusH2.exists_eq_div_conj`.

Finally `order_two_coboundary` works with an arbitrary additive coefficient
group. It reads off $c(1,a)$ and $c(a,1)$ from the two-cocycle equation,
then applies norm surjectivity to the invariant $c(s,s)+c(1,1)$ to obtain
$f(s)$. With $f(1)=c(1,1)$ the coboundary identity follows in all cases.
This calculation allows unnormalized cocycles.
