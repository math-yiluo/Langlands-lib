# Scaled Cartan comparisons on derived covers

`DescentCartanCoverStatement` is an internal step for passing from a pair
of reductive groups to a nonstandard triple. Let $H,E$ have rational
chambers and be quasi-split over a field of characteristic zero. Use any
simply connected derived covers $X:G\to H$ and $Y:B\to E$ whose specified
bijections of root indices preserve and reflect simplicity.

A `CartanMatch H E` consists of a bijection $f$ of all signed roots from
$E$ to $H$ and strictly positive integer factors $m_i$. It respects the
chosen positive systems. The bijection is Galois equivariant, the factors
are Galois invariant, and the Cartan integers satisfy

$$
 m_i\langle \alpha_{f(i)},\alpha_{f(j)}^\vee\rangle_H
 =m_j\langle \alpha_i,\alpha_j^\vee\rangle_E.
$$

The conclusion gives a `Triple G B` with index map and factors read
through $X,Y$. Thus on the coroot indexed by $X^{-1} f(Y i)$ the
rational pushforward gives $m_{Y i}$ times the coroot indexed by $i$.
The transpose scales the corresponding root by the same factor. Any
triple on these same groups with the same rational pushforward is equal
to the resulting triple.

The construction is motivated by the perfect rational pairing on the
covers. The coroot spans are full, so the displayed equality tests all
relations needed for the scaled maps on roots and coroots. Positive
simple rays are the extreme rays of the positive cone, which explains
why matching the positive systems suffices. In the uniqueness assertion
the positive factor and signed index are determined by a coroot ray in
a reduced root system. The two groups downstairs can have centres of
different dimensions. The input contains no isogeny on their full tori.
