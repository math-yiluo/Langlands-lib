# Positive principal trace from product orbital values

Fix a proper induction, a matrix chart `C` on a nonarchimedean ambient group, the table transfers `D`, a residual representative $s$ and `PrincipalFactors` $F$ for the padded and residual choices. Assume second countability of the GL block groups and of the principal groups of `D`. Write $L,Q$ for the upper and lower positive sides. These data already include the three first character relations in `PrincipalFactors` and an expansion $U=F.\mathrm{ct}(h)$ for each upper positive connected test $h$.

On the GL product with measure `C.dg`, `positiveRep` twists the inducing model by the upper positive character pulled back through the determinant in the GL chart. Smoothness of this pullback makes its kernel open, so admissibility follows from that of the inducing model. By the weighted test formula for twisting, `positive_weight` evaluates its character on the chart test of $U.\mathrm{gl}_m$ as the weight of that term in `PrincipalFactors.PositiveTrace`.

`PositiveRows` assumes a `PrincipalData.Cycle` for this twisted representation and the two principal data. It specifies rows $B_j$ detecting the lower principal character and, for each $j$, rows $A_{jk}$ detecting the twisted GL character. Detection means vanishing on the common kernel of the rows. The rows can be arbitrary distributions. In the orbital application the dependence on $j$ allows regularity conditions involving both arguments.

For each $h$ the `lifts` field supplies a principal test $b$ matching $h$ at $L$ and tests $c_m$ matching the remaining tests of $U$ at $Q$. Let $d$ be the sheet index of the two positive sides. For **every** expansion $E$ of $d$ times the normalized twisted constant term of $b$, the field requires

$$ (A_{jk}\otimes B_j)(E.\mathrm{contract}) =
   \sum_m A_{jk}(C.\mathrm{gl}.\mathrm{tests}\ C.\mathrm{theta}\ (U.\mathrm{gl}_m))\,B_j(c_m) . $$

`Detected.tensor_eq` applies Fubini to the difference of two tests, then detection on the second group and detection on the first group for each fixed $j$. Thus the displayed equality holds with the two characters in place of the rows. `PositiveRows.trace` chooses an expansion by `Cycle.Expansion.exists_test` and uses `Cycle.trace` under `ParabolicChart.InductionTraceStatement`. The left side with the characters is $d$ times the upper extended trace on $b$. Evaluation of the right side by `positive_weight` proves `F.PositiveTrace`.

`PositiveRows.orbitMap` additionally assumes second countability of the ambient group, smallness of the principal coset types in the transfers universe, `LeviRows` for the two ordered cuts, upper descent, both matching geometries and principal preimages for every upper negative connected test. It applies `LeviRows.orbitMap` to the trace comparison to give a nonempty `OrbitMap`. The existence of the rows, models, lifts and geometric comparisons remains a separate problem.
