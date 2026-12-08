# Constituents in an exact sequence

An operator constituent is an equivariant quotient \(J\) of an invariant
subspace \(W\). Along a surjective intertwiner \(p\), the inverse image of
\(W\) is invariant and its restriction to \(W\) is surjective. Composing with
the quotient map gives `IsOperatorConstituent.of_surjective`.

For `IsOperatorConstituent.ker_or_target`, restrict the quotient map to
\(W\cap\ker p\). Its image is invariant in \(J\). If the image is all of
\(J\), it exhibits \(J\) as a constituent of \(\ker p\). If the image is zero,
the quotient map factors through \(p(W)\) by the linear quotient by the
kernel of \(p|_W\). Equivariance of the resulting map follows from that of
both original maps. This is the simple-constituent form of additivity in
an exact sequence.

The compact and Lie actions form one family indexed by \(K\sqcup\mathfrak g\).
The two intertwining identities in `IsGKSubquotientMap` are the restrictions
of the operator-family identity to the two summands.

A surjective intertwiner makes its target a constituent. Inverting a
bijective intertwiner transfers constituents in the other direction. In an
irreducible module a nonzero constituent is presented on the whole module,
and the kernel of its presentation vanishes.
