# Changing the positive representatives in a signed enlargement

Local reflection calculations for the signed model of the comparison in
Mœglin–Waldspurger I.6.3(13) can use different positive representatives
of the unordered pairs. `RootSigns.reorient` retains the permutation
and changes the sign at each output by the choices at the output and
its preimage. The intermediate choices cancel in the multiplication law.

For an involution, the old sign is constant on each two-cycle.
`forInvolution` orders the finite index set and reverses one member of
each negative two-cycle. `forInvolution_neg` shows that the remaining
negative signs are precisely those on the originally negative fixed
indices. This concerns a choice of representatives pair by pair and
makes no assertion that they form a positive system of a root datum.

`Coordinates.reorient` inverts both root and coroot on the changed
directions. In degree zero, `change₀` multiplies the original component
by the product of coroots applied to the changed auxiliary coordinates.
In degree one, `change₁` multiplies the changed auxiliary coordinates by
the corresponding root values. Division gives both inverse maps. For
equivariance, reindex the coroot product by the inverse permutation and
check the two triangular action laws for each pair of choices and each
old sign. The differential commutes with these maps because it kills
the coroots and is killed by the roots.

`Coordinates.change` therefore gives a map bijective in both degrees
for the algebraic complexes obtained by restriction along the identity.
This restriction drops the cochain regularity test. Regularity on the
original complexes must be checked separately when it is needed.
