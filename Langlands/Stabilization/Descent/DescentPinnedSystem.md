# Realizing the lattice of a signed system

The two descended groups need different choices of integral lattice. The
ambient pairs on a torus $U$ describe the roots on a larger lattice than
may be needed. `Fold.Invariant R Y ρ` starts with a finite reduced datum
on the full lattices of $U$ and a sublattice $Y$ containing all the
coroots. On $Y$ the given Galois action must be locally constant on each
vector and transport both the coroots and the root functionals. The
action need not be the action defined by the original rational torus $U$.

`Fold.Coordinates` requires an integral identification of the whole
cocharacter lattice of the output pinning with $Y$, extending the map of
`Fold.Placement` on coroots. Each chosen character of $U$ induces the
corresponding root functional on $Y$. The range of the pairs, including
the original characters before restriction, is exactly $R$.

`DescentPinnedSystemStatement` asks for a quasi-split pinned group with
rational chamber and these coordinates. On every based derived cover
the supplied action on the coroot lattice differs from the rational
action by a Weyl element, in the direction specified in `WeylOnCover`.
If a prescribed integral height is nonzero at all coroots and its signs
are stable, the positive system must be the one it defines and the
rational action must agree with the supplied action on all of $Y$.
The general case imposes no sign requirement on the output.

This is an internal realization statement. Restriction to $Y$ keeps the
Cartan integers since it retains all the coroots. The dual lattice of
$Y$ supplies the characters. For the resulting root datum the projection
of the action to a based action gives the quasi-split descent construction
of `TorusRealizationProof`. The Weyl ambiguity acts on the coroot span
and transports through a based cover. For an invariant chamber the
projection already fixes the action. This file states the result without
proving it.
