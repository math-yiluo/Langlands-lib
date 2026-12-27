# Central shifts in integral coordinates

The comparison in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I, II.4.7(5)–II.4.8, pp. 308–309, uses the image of a split central parameter in the endoscopic space. The map on centers comes from I.1.7(1) and its continuation on pp. 10–11, applied to the Levi. The split torus has the Levi centralizer described in I.3.1(9)–(10), pp. 55–56. This module gives an internal coordinate calculation for that step. It takes the split tori and the map of character lattices as data.

`ShiftCoordinates K I` consists of a split commutative group scheme over the field $K$ with a chosen isomorphism of its character lattice with $\mathbf Z^I$. For finite $I$, a field embedding $e:F\to K$ and $a\in(F^\times)^I$, `point` gives a section over $K$. Its value under a character $\chi$ of coordinates $m$ is
\[
 e\left(\prod_i a_i^{m_i}\right).
\]
The monomials multiply both in the parameter and under addition of characters. Transferring their values to global units via `Scheme.ΓSpecIso` gives the homomorphism to which we apply the inverse of `characterLattice.pointCharactersEquiv`. The inverse law gives `point_apply` on global sections. Naturality of `Gm.affinePointsEquiv` on pulling the section back to the affine test $K$ gives `characterValue` in the field.

For a morphism $f$ of two such tori whose character pullback is `pullChar D`, `map_point` proves that the image of this section is the section with coordinates `torusMap D a`. Indeed the values of each target character agree by `LogGerm.eval_torusMap`, and characters separate the points of the split torus. The integer matrix here is the same one acting on parameters in the logarithmic germ calculation. The existence of the endoscopic morphism and its identification on lattices are separate geometric inputs.
