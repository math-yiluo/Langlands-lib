# Cover descent at an auxiliary central translate

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.4.2–3, pp. 301–303, use the ordinary form on an auxiliary
space after lifting the argument and averaging over the centre. The
ordinary transfer calculation used here is that of Waldspurger, *À
propos du lemme fondamental pondéré tordu*, §5.4, pp. 154–155 and
§§6.1–2, pp. 158–160. This module gives criteria for applying that
calculation to a node in the stable recursion.

`AuxiliaryArgument` fixes the matching and its height data at one
regular index. `Misses` tests every nonzero coefficient of each translated
row. It requires a presentation of the corresponding evaluation on a
class disjoint from the unit coset under rational conjugacy. To prove
`offUnit`, expand the translated lift by `AuxiliaryRows.atCenter_row`.
The finite linear combination belongs to the span of these disjoint
classes by closure under scalar multiplication and addition.

For a contributing node `AuxiliaryCover` specifies one central translate
whose height accounts for the unit coset, and a regular transfer with a
cover presentation. In the same ordinary test space and ordinary form,
the finite row at this translate must equal the matching row of that
transfer multiplied by the central character. The required equality is
on finitely supported functions, before evaluation of a weighted integral.

`expansion` derives the comparison at the chosen translate with
`AuxiliaryRows.liftAt` and the proved induced comparisons. Applying
`center_of_transfer` resolves the average, cancels the character and
retains the grouping of the transfer terms. `cancellation` applies this
to the ramified grouping, preserving its cancellation witnesses.
`barred` applies it to the specified ordinary Lie rows. The two results
have the same three geometric hypotheses as `CoverPresentation` and
require, respectively, ramified or barred charts for the chosen cover.
The matching, the height condition and the identification of coefficients
are hypotheses of the construction.
