# Closed saturation of a compact regular set

For a twisted chart with automorphism $\alpha$, `RegularSlice.saturation α S`
is the union of rational twisted conjugacy classes meeting $S$. Assume a
connected reductive group over a characteristic-zero nonarchimedean local
field and finite geometric outer order of $\alpha$. If $S$ is compact and
every point of $S$ admits a regular model, `isClosed_saturation` proves
closedness of this union in the whole space of rational points. This is a
topological lemma for controlling support in the matching equations of
Mœglin–Waldspurger, I.4.11(i), pp. 95–96.

## Proof

`separate_orbits` treats a regular point $p$ and an arbitrary point $y$
outside its rational orbit. Fix a compact neighborhood of $y$. On the slice
$up$ for $u$ close to the identity in the centralizer of $p$, `compact_regular`
bounds the conjugates of $p$ for all conjugators moving $up$ into that
neighborhood. By properness of the orbit map for $p$, the corresponding
cosets modulo the neutral centralizer lie in a compact set. Lift these
cosets into a compact set of conjugators using openness of the quotient map.
These representatives also work for $up$ because the centralizer of $p$
is commutative.

By continuity and compactness, all conjugators in this last set keep a
sufficiently small neighborhood of $p$ away from some neighborhood of $y$.
The slice theorem at $p$ then gives the same separation with arbitrary
conjugators. Compactness makes this separation uniform for $p$ in $S$,
proving that the complement of the saturation is open.
