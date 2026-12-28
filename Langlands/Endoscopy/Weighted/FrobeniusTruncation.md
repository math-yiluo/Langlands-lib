# Counting the truncated twisted fixed points

Work with `FrobeniusCentralizer.Cosets`, writing $J$ for the geometric
centralizer, $R$ for the principal subgroup, $D$ for its ambient degree-zero
subgroup in $J$, and $B=D\cap\partial^{-1}R$ for the group of lifts.
Write $K_0$ for the pointwise fixed subgroup used to form $G/K_0$.

`Truncation` assumes a $J$-invariant integrality test and representatives
$x_i$ of the integral $J$-orbits matching a twist $j$. These are given
before requiring the exact equation or imposing truncation. The degree
map onto $\Lambda$ has fibres the cosets of $D$. For each representative
one gives the set $H_i$ of degrees such that $t x_i$ passes the truncation
test precisely when $\deg(t)\in H_i$. This allows the shifted lattice test
for a convex body without needing a vector space in the counting argument.

`Point` consists of integral cosets passing truncation and satisfying the
exact twisted equation for some principal multiple of $j$. The group $B$
acts on these points. Indeed `solves_translate_iff` ensures the equation is
preserved, and a translate by $B$ does not change the tested degree.

For a representative and an allowed degree, `exists_translate` first uses
`matches_iff` to solve the equation by a degree-zero translation. A fixed
element can then move the solution to the prescribed degree. Choosing such
a solution for each pair gives `base`. For any point $t x_i$, its ratio of
translating elements with the chosen solution in that degree belongs to $D$
and has principal boundary. Thus the chosen orbits cover all points.

Let $L_i$ be the stabilizer of $x_i$ in $J$. Assume $L_i\le K$ with finite
index for a common $K\le D\cap\ker\partial$. Equality between translates
of two chosen solutions forces equality of their indices $i$ by separation
of the original orbits. The translating elements then differ by an element
of $L_i$, so the degrees agree. Commutativity of $J$ gives the same
stabilizer $L_i$ at the chosen solution. These results construct `table`
for the quotient of `FrobeniusCentralizer` under its finiteness assumptions.

For finite index set and finite hit sets, `table_card` applies
`OrbitTable.mass` to calculate the groupoid cardinality for the action of
$R$ on `Point` as

$$
 \frac{[B:RK]}{|R\cap K|}\sum_i |H_i|\,[K:L_i].
$$

The prefactor is the centralizer factor, whose expression in terms of the
kernel on coinvariants is proved in `FrobeniusCentralizer.quotient_factor`.
