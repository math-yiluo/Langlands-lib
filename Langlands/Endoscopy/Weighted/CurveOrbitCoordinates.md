# Adelic orbit coordinates from return maps

Fix a smooth curve over a finite field, with formal coordinates and a choice of initial geometric branch at every closed point. Let $H$ be commutative on the curve. Take indexed local orbits for the individual return actions on centralizers $J_x$. `CurveFrame.OrbitCoordinates` specifies isomorphisms from these groups to the loops of the disc pullbacks of $H$ over the chosen residue embeddings. They must intertwine the return actions with residue Frobenius. The preimage of the integral ambient subgroup under the orbit embedding must correspond to the integral loop image outside finitely many places.

Suppose $H$ is affine. `atPlace` applies the isomorphism in each branch and takes the inverse cyclic chart. Under the curve frame hypotheses this gives `coordinates` for the restricted family of cyclic orbits. The product test for membership in the integral image proves the cofinite condition defining the coordinates. `level_iff` gives the precise level at every place, using integrality of all branch loops, even where the comparison with the ambient model was not required. By the rotation formula for the chart and the return condition on each isomorphism, the transported local Frobenius is the cyclic orbit action. This also identifies the adelic endomorphisms. When the geometric group is smooth, `principal_iff` expresses principality by the existence of one generic section whose restrictions have the prescribed loops on all branches. The proof uses injectivity of each cyclic chart.

For a smooth affine $H$ with geometrically connected fibres and toric geometric generic fibre, take an unframed Picard representation. `presentation` uses the connected-model quotient with the whole adelic group as degree subgroup. This computes the obstruction before any degree restriction used in counting. `contribution` sends the ordinary index at $x$ to its global component class. The formula `contribution_first` inserts a representative only at the first branch at $x$ and takes the obstruction of the resulting adele.

In particular, write $P$ for the principal subgroup, $F$ for the restricted cyclic action and $d$ for the geometric obstruction in additive notation. For a restricted tuple $c$ with ordinary values $v_i$ supported in a finite set $Z$, `matching` gives
$$
 \frac{p_c}{(Fj)^{-1}}\in P\,\{t/Ft\mid t\text{ adelic}\}
 \quad\Longleftrightarrow\quad
 \sum_{i\in Z}\mathrm{contribution}_i(v_i)=d(j),
$$
where $p_c$ is the family parameter of the adjusted representatives. This applies the geometric orbit index theorem using the proved identification of Frobenius actions. Each closed point contributes once.
