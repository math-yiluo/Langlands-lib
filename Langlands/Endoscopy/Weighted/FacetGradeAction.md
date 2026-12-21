# Recovering an action on a Levi grade

In the change of variables of Waldspurger, *Endoscopie et changement de
caractéristique, intégrales orbitales pondérées*, §5.3(6), an element of
a Levi compact acts on the argument of a Levi test. It also translates
the variable in an ambient compact. When the test records an action on a
larger grade, one needs to recover the first action from the second.

For a restriction from \(R_0\) to \(R\), `Transport.Restricts.gradeEmbedding`
keeps the toral part and extends root coordinates by zero. `index_mem` uses
the inverse permutation on \(R\) to show that each tame operator preserves
both \(R\) and its complement in \(R_0\). Thus the equations defining the
grade hold on \(R\) by restriction and on the complement by vanishing.
Evaluation at the included indices proves injectivity.

`pullAction` applies an outer permutation to the embedded argument, then
uses a left inverse of the embedding. Only its values for permutations
preserving the embedded grade have an intrinsic interpretation. For an
`Inherited.At.Inclusion` with compatible coordinates, `embed_reduce`
identifies the embedding with the reduction of the differential.
`embed_action` lifts a grade vector to the lattice, uses equivariance of
the two reductions and applies naturality of the adjoint action.
Consequently `pull_action` identifies the recovered action with the actual
action on the smaller grade.

`inflate_action` concludes that evaluating an inflated test at
\(\operatorname{Ad}(y)X\) equals evaluating the inflation at \(X\) after
precomposing the test with the recovered action of \(y\). The calculation
on the lattice is equivariance. Off the lattice both values vanish since
the inverse of \(y\) also preserves the lattice.
