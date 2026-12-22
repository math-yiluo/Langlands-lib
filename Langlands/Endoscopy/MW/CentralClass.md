# Central Weil classes in torus and matrix coordinates

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5, pp. 8–9, takes a class in $H^1(W_F,Z(\widehat G))$ and
uses a representative in the equation defining endoscopic data.
`CentralClassStatement` compares this part of the definition with
`Data.IsCocycle` and `Data.Cohomologous` in `Endoscopy.Data.Basic`.

For a based root datum `D`, `dualCentre D` consists of the complex torus
points annihilating every coroot. Its characters come from the integral
cocharacter lattice modulo the coroot lattice, including torsion.
`centreAction` restricts the dual torus action to this subgroup.
For any topological space $W$ with group structure and action $s$ by
automorphisms, `centralCocycles D s` consists of maps $a$ continuous in
each torus coordinate and satisfying $a(vw)=a(v)\,{}^v a(w)$.
`CentralH1 D s` is the quotient by those cocycles of the form
$w\mapsto z\,{}^w(z^{-1})$. This definition by intersection also makes
sense without continuity hypotheses on the action. In the local application
$W$ is the Weil group and $s$ comes from the star action.

The statement gives surjectivity of the class map and the exact formula for
equality of classes. For the comparison, `CentreCoordinates` specifies a
multiplicative identification with the center in a matrix model whose
projection is onto $W$. It tests continuity of maps out of $W$ in both
directions and requires agreement of the action with conjugation by any
lift. Under these hypotheses the statement gives a unique lattice cocycle
for each matrix cocycle, the converse, and agreement of the two equivalence
relations. It does not construct a representation of the dual group.
