# Changing the tempered twists by principal comparison

This is an internal sufficient criterion for the extra tempered identities in
[LocalAubertComponentMatching](LocalAubertComponentMatching.md). It uses the
ordered twisting characters of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, §1.6 and Remark 1.6.1 (pp. 21–22), the tempered range
of Hypothesis 5.1.1 (p. 97) and the character argument of Theorem 5.4.1
(pp. 102–103).

`Side.PrincipalLink.point` uses the principal preimages of
[RepresentativeExchange](RepresentativeExchange.md) in the point convention.
Transport each connected test to its actual packet key. The principal
identity at each key then equates its point distribution to the extended
GL trace of its preimage, and the two traces agree by the link.

`tempered_principal_pair` selects a prescribed ordered choice in order to
apply the degree sum in `localFactors`. Both degrees satisfy the weak bound,
even when one equals the original degree. Each multiset before twisting
lies in the original block multiset, and the twists preserve the Arthur
dimensions. Both keys are therefore tempered. `localIndex` with the trivial
endpoint gives their principal identities with the actual subgroup indices.

For a changed choice, `Atlas.Linked` asks for a chart at the original choice
on the same atlas. Each normalized match in the changed chart must have a
normalized match in the original chart against the same supported full test,
with principal links from positive to positive and negative to negative.
The principal preimages and the equalities of extended traces are explicit
hypotheses. The two original side keys need not equal the two changed keys.

`ordered_of_linked` applies the ordered identity of the original chart and
the four tempered principal identities to compare the two products.
`changedCharts_of_links` uses this only at entries changed by the coherent
system. `LinkedSystems` retains the ordered cuts and requires these links
at the exchanged tempered key. `componentTwists_of_links` then supplies
`ComponentTwists` for one installed atlas covering all the target choices.

`component_orbital_of_links` applies this criterion under the component
version of Hypothesis 5.1.1. Principal reduction, stage geometry, assignment
outside the overlap and reference tests remain inputs. The proof requires
no further packet identity for the changed tempered twists. It leaves the
existence of the stated comparison data open.
