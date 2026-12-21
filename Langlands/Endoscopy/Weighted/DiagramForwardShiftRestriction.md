# The elliptic Levi and the central shift with the forward Weyl action

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
pp. 149–150, and §5.4, pp. 152–154, uses a standard Levi on both
sides of the ambient covering map. `DiagramForwardShiftRestrictionStatement`
formulates the compatibility that allows the same central parameter
to be used in these two Levi subgroups.

Let $K$ be an algebraic closure of a field $F$ of characteristic zero.
Write $f:P\to N$ for the covering Levi map of `D` and $R\to P$ for
the inclusion in `E`, a [`DiagramForwardEllipticFace`](DiagramForwardEllipticLevi.md) for the same
inner comparison. In the application $P$ and $R$ are the inverse images
in the simply connected cover of the ambient derived group. The
cocharacter map $f_*$ is `D.coverMap`. Assume the simple systems
correspond under the root bijection of `D`, the coroots agree under
$f_*$, and the chosen chamber of $N$ is Galois-stable.

The conclusion supplies a standard Levi $S\to N$ for $f_*\nu$ and a
`DiagramForwardRestrictedShift`. The cocharacter of $S$'s centralizer
description is the composite over $F$ of the one defining $R$ with
$f$. The covering square commutes, $R$ is the full preimage of $S$,
and the root bijection restricts. The Weyl change in `E` induces the
corresponding permutation downstairs. After inclusion into the torus
of $N$, the smaller torus comparison equals the original comparison
followed by this Weyl action. The action on cocharacters uses
`w.val.coweightEquiv.symm`, the inverse transpose corresponding to
the forward root permutation. The `inner` field of
[`DiagramRestrictedShift`](DiagramShiftRestriction.md) instead uses
`w.val.coweightEquiv` itself. On the ambient central lattice the two
maps agree without a correction. The smaller `DiagramShiftData` uses
the restricted endoscopic comparison and retains the original
ambient group for the central term.
