# Central translation of the induction identities

In §3, pp. 27–28 of *A stable trace formula III. Proof of the main theorems*,
Arthur uses the basis $R_{\mathrm{unip}}$ and the subset induced from
elliptic elements of proper Levi subgroups. This module reduces the two
induction identities for a translated basis to identities over the identity
element of the group.

`constant_pull` is the compatibility of the constant term $C_L$ on orbital
classes with the pullbacks by compatible central points $w$ in a Levi and
$z$ in the ambient group. With compatible neutral measures, it gives

$$ C_L P_z = P_w C_L. $$

On a Levi regular point $q$ that is regular in the ambient group, the
translated point $wq$ has ambient image $z j(q)$, where $j$ is the Levi
chart. Thus $wq$ remains regular in the ambient group. Apply `SourceLevi.eval`
and the regular evaluation formula for central pullbacks to get equality on
those rows. Levi separation gives equality on the whole orbital quotient.

`InducingLevi` specifies an untwisted proper Levi with chart origin at the
identity, central lifts, compatible measures, height parameters, basis and
parabolic labels. `lower` indexes the translated lower basis by the ambient
central points. `InducingLevi.translated` dualizes the pullback identity to
compute induction of these lower translates.

`tableOfIdentity` assumes that each parabolic basis vector at the identity
is induced from a lower vector with nonparabolic label and that induction
of every lower basis vector belongs to the span of the parabolic vectors.
Applying the dual pullback to the first equality and to the span in the
second condition gives `InductionTable` at all translates. The description
of the test restriction by vanishing of constant term germs in
`InductionTable.zero_iff` therefore applies to this family.
