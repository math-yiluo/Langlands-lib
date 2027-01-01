# Shape and dimension of one absolute factor

`DescentShapeStatement` isolates the root datum calculation behind the
ambient entries of cases (6)–(12) in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, III.6.1, pp. 378–379. This is a
derived statement. It makes no assertion about which subsystems occur as
$I(t)$ and gives no proof.

The hypotheses are a finite reduced root datum on finitely generated
lattices, a base, and a nonidentity permutation of its support preserving
the ordered Cartan pairings. Irreducibility is expressed on **all** root
indices by chains of nonzero pairings. The nonidentity condition ensures
that the base is nonempty. In the application, the permutation comes from
the first return of a twist to one factor. Establishing nonidentity in that
application is a separate step.

`Diagram` specializes `FiniteCartanMatrix.HasCartanMatrix` to a function of
two indices. It requires an exact numbering of the base with the root as
first argument and the coroot as second. `HasShape` couples the matrix to
the order of the permutation. The conclusion gives one `DescentRank.Shape`
with those data and with `Shape.dim` equal to the number of roots plus the
cardinality of the base. This is the dimension of the adjoint factor,
independent of any central torus in the datum.

| Diagram | Range | Order | Dimension |
| --- | --- | --- | --- |
| $A_{2m}$ | $m\ge 1$ | 2 | $(2m+1)^2-1$ |
| $A_{2m-1}$ | $m\ge 2$ | 2 | $4m^2-1$ |
| $D_m$ | $m\ge 4$ | 2 | $m(2m-1)$ |
| $E_6$ | | 2 | 78 |
| $D_4$ | | 3 | 28 |

The list comes from the irreducible finite Cartan types with a nontrivial
symmetry preserving all ordered entries. For example, the three outer
vertices in $D_4$ allow both transpositions and three-cycles. The order
distinguishes the two rows even though their dimensions agree. A twist
cycle of several factors requires a separate multiplicity for its length.
