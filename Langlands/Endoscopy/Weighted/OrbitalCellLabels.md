# Labelling local twists by measured orbital cells

`OrbitCells` consists of one object $r_i$ per index, a covering by arrows to these representatives, separation of the indices by arrows, and positivity of each natural automorphism cardinal. In a groupoid the index reached from an object is unique. Indeed two arrows give an arrow between their targets by inverting the first. This also makes the index constant along arrows, giving `label`.

For each $i$ the full fibre of `label` is finite and has cardinality $1/|\operatorname{Aut}(r_i)|$ (`single`). To see this, present that fibre by $r_i$ alone. All arrows from this representative to the family are its endomorphisms, and positivity of the natural cardinal ensures finiteness. Apply the groupoid presentation formula with weight one. No finiteness of the whole index set is needed for this step.

For a standard local Lie family and a regular parameter, take the classes $c$ and integral double cosets $j$ of `LocalChamberCells`. Assume the twisting elements $p_c$ partition the twisted point groupoid by their Frobenius-conjugacy classes and that the rational coset models `IsOrbitalModel` hold with common kernel volume $V$ for the given Haar and quotient measures. `LocalLieFamily.orbitalCells` constructs `OrbitCells` indexed by $(c,j)$. The representative has twist exactly $p_c$. The twist partition and `FixedCell.nonempty` give coverage. An arrow between two representatives shows that the source belongs to both twist classes, so uniqueness gives the same $c$, and separation within that class gives the same $j$.

Write $m_{c,j}$ for the groupoid cardinality of the full fibre at the label and $D$ for `halfDensity`. Let $A$ be the chamber cells with class coefficient $\chi$. The individual automorphism formula and the density in `localLabels` give
$$
  m_{c,j}=V\,\nu_c(A_{c,j}),\qquad
  m_{c,j}\,\chi(c) D=V\,A.\operatorname{mass}(c,j).
$$
The formula keeps the measure of the actual region in the left quotient.

`positiveOrbitalCells` uses the positive coefficient and assumes the Weyl order is a unit in the separable closure. If the models have kernel volume the reciprocal of `pinnedOrder`, `positiveCoeff_eq_inv` identifies this with the coefficient on every class. Cancelling the nonzero reciprocal gives $m_{c,j}D=A.\operatorname{mass}(c,j)$. The existence of the models with this normalization and the twist partition remain hypotheses.
