# Orbital product formulas from the stable quotient

Arthur, *The Endoscopic Classification of Representations*, §3.5,
p. 161, uses products of compatible local families with unramified
units outside \(S\) in passing to (3.5.9). `BlockEvaluationStatement`
gives a sufficient criterion for the orbital evaluations used in this
construction. It concerns the restricted tensor model of `BlockLifting`.

For each global row \(j\), `Indices` chooses strongly regular indices
\(j_i\) for all blocks \(i\), and a measure conversion \(w(j)\).
`productRows` reads both orbital maps at those points. Write \(u_p(j)\)
for the stable orbital integral of the reference unit and \(V\) for the
joint infinite block together with the finite places in a finite set \(S\).
The hypothesis `Evaluates` places all exceptional blocks in \(V\), assumes
\(u_p(j)=1\) outside a finite set depending on \(j\), and specifies the
stable quotient evaluation at the stage \(V\) by
\[
  R([y])_j =
  w(j)\,\operatorname{orbitalAt}_V((j_i)_{i\in V},y)
  \prod_{p\notin S}u_p(j).
\]
Here \(y\) ranges over the entire stable test tensor space at this stage,
and the class includes the outside reference units. The hypothesis is on
the evaluation map in the stable coordinates. It does not assert a
product formula on the source.

The conclusion gives equality of the source and stable unit rows off
\(S\), and both formulas in `ProductRows.Factors`. For each Hecke
product these formulas separate the joint infinite factor, the individual
finite factors in \(S\), and the convergent outside product. No measure
change beyond the common \(w(j)\) occurs. Applying the result coordinate
by coordinate with the level and row identifications `Refines` gives
`ProductData.RestrictedFormulas` for a localization containing all
infinite places. This step only uses the forward transfer inputs of the
matrix. The chosen coordinate may be composite.
