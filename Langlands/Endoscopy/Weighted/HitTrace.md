# Fourier coefficients of chamber counts

Let $D$ label a chamber table with a finite abelian group $S$, invariant $i(c)$, character $\chi$, and common factor $d$. For a fixed face, discrete subgroup and truncation parameter, write $P_l$ for `ChamberCells.Index` at $l\in S$. Its entries record a class $c$ with $i(c)=-l$, a chamber cell $j$ and a translating lattice element giving a hit. Write $X_{cj}$ for the finite multiplicity space in the label.

The two definitions `ClassLabels.hitMass` and `ClassLabels.hitTrace` are

$$
 m(l)=\sum_{(c,j,\gamma)\in P_l} b q^r d\,\# X_{cj},\qquad
 T(\psi)=\frac{1}{\# S}\sum_{l\in S}\psi(-l)m(l).
$$

These formulas derive from `ClassLabels.residual` in `PlaceClassLabels` and the class constraint in `TwistedCellCounts`. In particular, the minus sign in the transform evaluates the character on the invariant of the class giving the hit.

`hitTrace_count` sums $\psi(l)T(\psi)$ over all characters. Orthogonality on the dual group leaves exactly $m(l)$. Expanding the multiplicity sum shows that two characters agreeing on every $i(c)$ have equal coefficients (`hitTrace_eq`). For an integral base, `ChamberCells.sum_residual` identifies this mass with the class sum of truncated masses, so $T(\chi)$ satisfies `ClassSpectrum` (`hitTrace_spectrum`).

Finally, `trace_eq_hitTrace` proves uniqueness for any twisted point data on the same table. Summing the residual mass identity over the point fibres gives $m(l)$ as their groupoid cardinality. Apply `ClassSpectrum.inversion` to the index set $S$ with invariant $l\mapsto-l$ to recover every trace coefficient. This last assertion uses the point data as a hypothesis and needs no integrality of the base.
