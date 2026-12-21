# Measured orbit extensions for ordered constant terms

`PacketTable.Transfers.OrderedDescentStatement` gives a sufficient geometric
condition for `OrderedCuts.Descent` in [ordered induction](OrderedLevi.md).
The motivation is the comparison of transfer factors preceding Lemma 6.1
in Hiraga, *On functoriality of Zelevinski involutions*, p. 1642. This internal
criterion works with individual quotient measures and the two ordered factors.
It uses [parabolic descent](../SimultaneousTransfer/ParabolicIntegral.md)
through the orbit extension condition of [principal descent](LocalPrincipalDescent.md).

## Two descriptions of an orbital integral

A packet row has terms indexed by $j$ with complex weight $w_j$. Its
conjugating group is the identity component. `LocalGroup.Measured` gives
an ordinary orbit $A_j$ for each term in coordinates $\iota:G\to L$.
For an ambient row the coordinates are the inclusion of the selected open
subgroup with restricted Haar measure. For a Levi row they are the identity
on the Levi. The data include a measurable equivalence of the two quotient
spaces preserving their measures and identifying their maps to $L$.
This identification is an explicit hypothesis even for the outer component.

Write $d(A)>0$ for the discriminant multiplier in `PrincipalCuts.Orbit.value`.
The coefficient row applied to values $v$ is
$$
   \sum_j \frac{w_j}{d(A_j)} v(A_j).
$$
The division removes the extra normalization when $v$ is an orbital integral
already multiplied by $d$. `CompatibleValues` requires $v(A)/d(A)$ to agree
with $v(B)/d(B)$ under any measure-preserving measurable equivalence of the
quotients intertwining their orbit maps. The first conclusion asserts this
for the normalized values of every Schwartz–Bruhat test on $G$.

## Extension and comparison

For a cut, `Cut.descent` uses its parabolic chart, Iwasawa measures and
normalized constant term on the open subgroup, with trivial twist and
trivial character. `Extension` assigns to each Levi orbit an ambient orbit
at the included point. It requires identification of centralizers with
their Haar measures and the relation
$$
  d(A^{\mathrm{amb}})=d(A)\,\mathrm{root}(A)\,a
$$
where $a$ is the Jacobian in the unipotent commutator formula. The extended
row uses $v(A^{\mathrm{amb}})$ in place of $v(A)$ and retains the
coefficient $w_j/d(A)$.

For each Levi parameter, `MeasuredDescent` requires three such extensions
and one finitely supported family $c_\delta$ on ambient parameters. Against
all compatible values the extended source row must equal the sum of the
ambient source rows with coefficients $c_\delta$. Against two independent
compatible value functions the product of the extended positive and negative
rows must equal the sum of the corresponding products of ambient rows
with the same coefficients. This formulation permits changes of orbit
representatives. It imposes no equality on individual test functions.

The second conclusion is that these conditions imply the two orbital
identities on constant terms in `OrderedCuts.Descent`. Verifying the
quotient identifications and the coefficient comparison for a given
endoscopic datum remains a separate hypothesis.
