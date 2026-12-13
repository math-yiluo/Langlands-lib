# Valuations of elementary coroots

`HasCorootOrders` expresses two conditions on a torus element for a given
matrix entry. The diagonal entry at the row has order one and the reflection
negates the orders on the diagonal. The split, inert, even middle and odd
middle coroots evaluated on an element of order one all satisfy these
conditions. Indeed the block embeddings give the first diagonal entry
explicitly, with order preserved by the fixed field embedding in the middle
cases. Each conjugation formula `leviConj_splitCoroot`, `leviConj_inertCoroot`,
`leviConj_middleCoroot` or `leviConj_oddCoroot` inverts the torus element.
Reading the diagonal under permutation conjugation gives the sign change.

For an elementary entry the reflection swaps the two endpoints, so the
entry weight takes value two on the valuation vector $v$. By
`latticeOrd_latticeAction` and injectivity of the diagonal orders, the
reflection sends $v$ to $-v$. Thus `latticeAction_entryReflectionFamily`
gives $v-2e^\vee=-v$ for the matrix coroot $e^\vee$. Cancellation in each
integer coordinate proves `MatrixChart.valuation_eq_entryCoroot`.
Finally `coroot_eq_entryCoroot` identifies the root datum's coroot, and
`toMonoidHom_eq_of_valuation_eq` gives `MatrixChart.z_eq_of_hasCorootOrders`
for every unramified character.
