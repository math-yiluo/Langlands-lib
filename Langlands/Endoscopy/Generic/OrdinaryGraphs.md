# Ordinary matching on fixed Cartans

Let $C$ be an ordinary context for $G,S,H$ over a nonarchimedean local
field $F$ of characteristic zero with algebraic closure $K$. Take
compatible kernels $P,R,Q$ for one additive character. Fix regular
points $x$ of the Lie algebra of $G$ and $y$ of the Lie algebra of $H$.

`OrdinaryGraphsStatement` gives finitely many linear equivalences
$e_i\colon\mathfrak g_x\to\mathfrak h_y$ carrying the self-dual measure
`P.dZ x` to `Q.dZ y`, and open subsets $U_i\subseteq\mathfrak g_x$.
For $v\in U_i$, both $v$ and $e_i(v)$ are regular in their ambient Lie
algebras. For every $D$ satisfying `OrdinaryGeometry C D` and
`OrdinaryComparison K D P Q`, every $v\in\mathfrak g_x$ and every
$w\in\mathfrak h_y$ belonging to the row set of $D$,
$$
 D.\mathrm{image}(w,v)\quad\Longleftrightarrow\quad
 \exists i,\quad v\in U_i\ \text{and}\ e_i(v)=w.
$$

The graphs may overlap. This form of the ordinary Lie transfer relation
for AGIKMS, Appendix D.3, pp. 183–185, follows by combining the measured
diagram parametrization with the rational Weyl fibre count.
