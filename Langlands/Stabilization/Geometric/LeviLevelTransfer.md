# Two applications of the unramified identity

Arthur, *A stable trace formula I. General expansions*, §8, Proposition 8.1
and §10, pp. 139–140, uses (8.2) both before and after the change from
Levis of the quasi-split form to Levis of the group. `LeviLevelTransferStatement`
expresses these two steps. The system `X` includes the recursively defined
stable functions. Its local models supply the splitting laws and the
single-place inputs of Proposition 8.1.

## Before the change of Levi

At a Levi $R$ of the quasi-split form and a datum $R'$, `LevelProducts`
records the individual factorizations for one test. Write $c$ for the
transferred constant term at the factor on $V$. The local value on an
extension $G'$ is $s^{\widetilde G'}_{\widetilde R'}(\ell')c$, and the value
called `I` in the correspondence is $r^G_R(\ell)c$. These are zero when
there is no product. The matching of labels identifies the full extension
set with the proper extensions together with a single additional label
precisely when the ambient group is quasi-split and the datum is
distinguished. Its weight is one. The value `S` on this label has the
same factorization, and `S` vanishes for the other data in the quasi-split
case. These identifications, including the weights, are hypotheses.

The result is `LocalFormula`, the decomposition of the proper extension sum
as `I` minus the quasi-split correction. It also gives `VanishingInput`.
Here $c$ vanishes by definition when $R$ does not come from the group,
as on p. 140. This is specific to the constant terms in Proposition 10.3.

## After the change of Levi

For a proper Levi $M$, `RamifiedImages` identifies each product coming
from a datum excluded at $V$ with an image of a ramified datum in the
unramified system. It specifies the transferred factor and a local model.
The conclusion supplies the vanishing on those products needed in
`LeviLevelInputs` to enlarge (10.13) to the data for $S$. All remaining
hypotheses are retained from `LeviLevelData`, including Global Theorem 1(b)
for the smaller quasi-split Levi on admissible elliptic indices and the
support and largeness conditions of `LeviLevelRows`.
