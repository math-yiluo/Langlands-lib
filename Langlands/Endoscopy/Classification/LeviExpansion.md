# Jacquet character expansion on a component

`PacketTable.acting x s` selects the group on which to form normalized
Jacquet modules and induce them back. For an even orthogonal group at a
representative outside the plus subgroup it is the full group. In all
other cases it is the given open identity component. This is the same
case distinction as in `PacketTable.duality`.

For the selected subgroup $H$ of a packet group $L$, `LocalGroup.Cuts`
assigns to each index $p$ a `LocalGroup.Cut` and an exponent $a_p$.
Both the normalized Jacquet module of every restricted irreducible label
and its normalized induction back to $H$ are required to be admissible.
`Cuts.levi` extends the Jacquet character linearly in the labels. For an
individual label $\pi$, `Cuts.alternating` is the distribution
\[
 \sum_p(-1)^{a_p}\Theta_{i_p r_p(\pi|_H)}(f|_H).
\]
Finiteness is required for this sum. The Haar measure on $H$ is the
restriction of the one in the packet table.

The intended indices are standard parabolics on the identity component,
with exponent the split centre dimension. For the outer calculation use
parabolics stable under the outer involution together with their extensions
to the full group, with the dimension of the fixed split centre. These
choices and their correctness are external to the finite expansion.
`Models.Induction` requires equality of the indicated inner or outer model
distribution with `Cuts.alternating` on each label, only on tests supported
on the component in question.

`ComponentExpansionStatement` assumes `LocalGroup.InductionCharacterStatement`,
$J$ equal to the duality of these models, and `Models.Induction` at the
specified key and representative. It asserts for every finite virtual
character $v$ and every such supported $f$ that
\[
 (J.\mathrm{realize})(v)(f) =
 \sum_p(-1)^{a_p}\Theta_{r_p(v|_H)}(f_p).
\]
Here $f_p$ is `Cut.constant`, incorporating the positive half modulus.
The right side is `Cuts.expansion`. This conditional step uses the character
formula followed by linearity. It does not identify the parabolics or
establish the model comparison.

The component convention comes from Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
§4.4 p. 88. The alternating sum in Xu, Appendix A, pp. 946–947, motivates
this formulation for the two components with a single measure convention.
