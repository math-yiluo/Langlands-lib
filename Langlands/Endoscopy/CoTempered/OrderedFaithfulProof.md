# Faithfulness in the ordered comparisons

`orderedFaithful` proves the three conditional comparisons of
[OrderedFaithfulStatement](OrderedFaithful.md). The action on finite-length
representations must distinguish morphisms in the reflection argument.
`RationalRealization.aubertAction_faithful` supplies this property by
[transporting exactness and preservation of irreducibles](RationalAubertActionExact.md).
The proof needs no natural identification of the square of this action with
the identity. It retains the induction models, analytic regularity and packet
hypotheses of the statement.

## Connected inductions

`connected` uses the given equivalence of residual occurrences and its label
equality. Uniqueness of the group key identifies the groups of the two rows.
The helper `action` equips the rational action $D$ with the prescribed effect
on irreducible labels, and `changeGroup` identifies its transport with applying
$D$ to the pullback of the original induction.

Fix a residual occurrence. Write $W$ for this pullback, $V$ for the target
induction and $J$ for opposite induction. The data in
[`OrderedConnected.Models`](OrderedConnected.md) give an isomorphism
$\mu:V\simeq J\tau$. The original induction model, the theorem
`rationalAubertOppositeInduction` and the Levi dual isomorphism compose to
$\alpha:DW\simeq J\tau$. Thus `Models.total` is
$\iota=\mu^{-1}\circ\alpha:DW\simeq V$. Forgetting to smooth
representations gives the required comparison of the whole inductions.

For one block, the normalization laws give bijectivity of the original
reflection by `Operators.selfMap_bijective`. In `reflection`, the second
clause of [OrdinaryInductionStatement](OrdinaryInduction.md) applies to the
additive, complex-linear, faithful action $D$. Its target identification is
$\alpha\circ\iota^{-1}=\mu$, as proved in `target`. Consequently the
supplied deformation of the two maps with their extensions removed has
exactly the required target. The resulting model gives descent and the
ordinary comparison for the actual self-maps.

## Analysis on the local system

`analysis` keeps the cuts and operator realizations and uses the terminal
comparison on the given terminal terms. For each pair of presentations it
chooses the assigned equivalence on the residual row. In the index-two case,
packet compatibility on the tempered original row and agreement of the duals
allow the given descent result to be applied. In the connected case the same
agreement lets `connected` use the prescribed packet duality.

The one-block normalization needed in this last step follows in `original`
from the lift and normalization results and the Levi comparison. Tempered
input gives residual ECR2 and multiplicity freeness. The even action supplies
the required reflection data on outer rows. In `normalize`,
`arthurPacketRealized` provides the unit, naturality and composition laws for
the unpaired maps. Each residual support class has an occurrence, unique by
multiplicity freeness. Thus `Operators.leviSignedTrace` applies with constant
pairing on that fibre and gives multiplicativity of the extensions. The
involutions used here act on the general linear factors.

## Restriction to the degree bound

For an outer row, `terminal` takes the whole presentations of the row and
its original. These have zero blocks, so `OrderedBounded.Needed` applies even
outside the induction range. Second countability from the operator realization
gives Haar regularity. The connected alternative for this pair would put the
specified reflection in the identity subgroup, contradicting `not_mem`.
The index-two alternative therefore provides the terminal terms.

`analysisData` combines these terms with the cut comparison and restricts
the operator and pair data to the induction range. `bounded` transports the
assignment, packet hypotheses and even action to the bounded system, then
uses `analysis` and the ordered comparison to obtain `OrderedSwap.ChartData`.

Finally `Connected.compat`, `Analysis.compat` and `Bounded.compat` specialize
the results to the earlier interfaces by dropping their extra assumptions.
Proof irrelevance identifies the witnesses of the opposite-induction statement
in the comparison predicates.
