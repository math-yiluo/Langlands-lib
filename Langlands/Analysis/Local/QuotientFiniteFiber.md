# Pushforward between nested left quotients with finite fiber mass

For subgroups \(L\le H\) of a group \(G\),
`leftQuotientProjection` is the map \(Lg\mapsto Hg\) from
\(L\backslash G\) to \(H\backslash G\). It is continuous for
the left-coset topologies of a topological group.

Suppose \(G\) is a locally compact second-countable Hausdorff
group and \(L,H\) are closed. Give the groups, subgroups and
quotients their Borel \(\sigma\)-algebras. Use measures finite on
compact sets on \(G,H,L\) and on \(L\) as a subgroup of \(H\).
The three subgroup measures are right invariant, the measure on
\(L\) is positive on nonempty open sets, and its counterpart
on the subgroup of \(H\) corresponds under the natural isomorphism.
Let \(\nu_L,\nu_H,\nu_{LH}\) be the compatible measures of
\(L\backslash G\), \(H\backslash G\) and \(L\backslash H\).
If \(c=\nu_{LH}(L\backslash H)\) is finite, then
`IsCompatible.map_leftQuotientProjection` gives
\[
(Lg\mapsto Hg)_*\nu_L=c\,\nu_H .
\]

A normalizing function for \(L\) has integral one on each
left \(L\)-coset. Apply the measurable Weil formula on \(H\) to
this function translated by \(g\) on the right. The integral
over \(H\) is \(c\), because the inner integral on \(L\) is
one using the corresponding measure. Thus division by \(c\)
gives a normalizing function for \(H\). The weighted formula
for measurable nonnegative functions now gives the measure
identity after testing on the outer quotient.

This is a consequence of the compatible quotient Weil formula
used in the integration on elliptic saturations in Harish-Chandra's
*Admissible invariant distributions on reductive \(p\)-adic groups*,
§§1.3 and 1.5–1.6. In the unit group application it compares
integration over the central quotient to integration over the
full stabilizer quotient when the relative quotient has finite mass.
