# Paired normalization of stable weighted Lie sums

This result connects the centralizer convention in Halleck-Dubé,
*The weighted fundamental lemma for non-split groups*, Remark 17.7,
p. 173, to the weighted integrals and stable subtractions of Definitions
16.1 and 16.5, pp. 149 and 152. The reference measure uses the reduction
mass of Waldspurger, *Endoscopie et changement de caractéristique*,
§3.1.1(1), p. 29.

Fix two affine tori $T,U$ over one nonarchimedean local field $F$.
A `TorusLieTower T` consists of a [stable tower](StableTower.md), a
[weighted Lie sum](StableMeasure.md) at each node, and topological group
isomorphisms of $T(F)$ with the stabilizers for every class at every
node. The ambient groups are Hausdorff and their Haar measures regular
and two-sided. `TorusLieTower.Evaluates` relates a measure $dt$ to the
vector of stable values obtained using the induced measures at all nodes.
The ambient measures and the real measures for Arthur's weights stay fixed.

Take such towers for $T$ and $U$ with possibly different index sets. In
character charts $e,d$ assume `CompatibleTori` for the nonstandard isogeny
$\psi$ and `GoodPrime` for the residue characteristic. Then
`PairedStableNormalizationStatement` asserts that each Haar measure on
either torus determines a unique vector. There are reduction measures
$dt_0,du_0$ which satisfy `PairedHaar`, giving vectors $z_0,y_0$.
For every matching pair $dt,du$ and corresponding vectors $z,y$ there
is a single positive $a$ such that
$$
 dt=a\,dt_0,\qquad du=a\,du_0,\qquad
 z_i=a^{-1}(z_0)_i,\qquad y_j=a^{-1}(y_0)_j.
$$
For all nodes $i,j$ and every complex $C$, the equality $z_i=C y_j$
is thus equivalent to $(z_0)_i=C(y_0)_j$. In particular one may take
the fixed-lattice coefficient at the chosen parameter. The factor can
vary with the parameter and the field. Comparison of the reference
vectors between fields is a separate question.
