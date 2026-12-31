# Counting dual characters on the group of rational classes

`AtCycle` requires row diagrams witnessed by a geometric datum with the [torus correspondence](../TransferFactor/ToralRelativeStatements.md). This existence condition passes to `CycleLabel` and the set `cycleLabels` through the witness for the cycle.

Consider inversion on the regular rows in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.4.9, pp. 91–92,
(4)–(5). A row can be labelled using maps of complexes into a single
pairing for that row. Different rows can use different complexes.
The following criterion is derived from pairing descent and finite abelian
duality.

## Characters from cycles

At a regular point $p$ write $Z_p$ for the **full** twisted centralizer and
$S$ for the [group of rational classes](RowKernel.md) in its geometric orbit.
Thus $S$ is the subgroup of $H^1(F,Z_p)$ mapping to the neutral class of
$H^1(F,G)$. The equivalence `toClasses` retains the underlying cohomology
class in the identification of the pointed fiber with $S$.

`RowAt.AtCycle` uses [common diagrams](RowDiagrams.md) for the root terms,
a commutative group scheme $A$, a map $f:H^1(F,Z_p)\to H^1(F,A)$ and
[dual cycle data](CycleVariation.md) $D$ for $A$. At any match $q$ on the
row let $a\in S$ be its [transporter class](RowCohomology.md). The condition
`DualChange.Evaluates` on the pairing term for $(q,p)$ requires adjoint maps
of complexes taking the geometric cycle to the image of a cocycle in $f(a)$
and taking the dual cycle of $D$ back to the dual cycle of the term. Each
comparison is allowed a boundary.

The **positive** label `CycleLabel` is the restriction to $S$ of the
character $D.\mathrm{character}\circ f$. When $A$ is a torus and the maps
are adjoint to a [Weil projection](WeilDual.md) as in `AtCycle.tate`, this is
the pullback of the local Tate character of the projected dual point.
Bilinear pairing descent across the two boundaries and adjointness compute
the geometric relative factor as $\chi(a)^{-1}$ for label $\chi$.
Indeed the relative root term is one. All classes occur among the row
representatives, so this determines the label uniquely even if several
choices of maps are possible.

## Counting without comparing the complexes of two rows

For labels $\chi$ on $r$ and $\xi$ on $b$, `CycleLabel.byCharacter_iff`
gives the exact condition for a change of rows by a character $\psi$ of
$H^1(F,Z_p)$,

$$
r.\mathrm{ByCharacter}(b,\psi)\quad\Longleftrightarrow\quad
\xi=\chi\cdot\psi|_S.
$$

For the forward direction evaluate on a representative of each class and
cancel the inverse characters. The reverse direction follows by substitution
at each match.

`cycleLabels` collects the distinct labels which occur. If all characters
of $S$ occur, use a row with trivial label as a base and a row labelled by
the inverse of each restriction to obtain [full variation](RowVariation.md).
Conversely assume every row through $p$ has a label. Given full variation
from a base labelled by $\xi$, extend $\chi^{-1}\xi$ to $H^1(F,Z_p)$.
The row for this change must have label $\chi$. Finally a finite abelian
group and its complex character group have the same order. Thus under the
labelling assumption `fullVariation_iff_count` identifies full variation
with equality of the number of distinct labels and the number of rational
classes. Sufficiency of this count does not require all rows to have labels.

This is a criterion for the regular character table. Existence of the maps
on the given pairing terms and the number of characters they realize are
separate geometric questions.
