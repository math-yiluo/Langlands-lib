# Non-containment of adjacent alcove fixers

`AlcoveFixerSeparationStatement` concerns a single local field with
finite residue field \(k\). Let a chart \(C\) realize the transport \(t\),
let \(C\) be normalized by the specified words, and choose chart
coordinates. Assume `WaldspurgerGood N (ringChar k)` and that the rank
of the character lattice is at most \(N\).

If regular positions \(c,y\) have exactly one separating wall, then some
element of the pointwise fixer of the alcove of \(y\) does not fix the
alcove of \(c\) pointwise. Equivalently, the intersection of the two
fixers is a proper subgroup of the fixer at \(y\).

This is an internal geometric ingredient for the rank-one Hecke relation
in Waldspurger (2009), §4.2, with the alcove subgroup of §4.4. The
comparison `AlcoveIndexStatement` applies with \(p=y\) and \(q=c\).
Writing \(K_v\) for the fixer and \(L_v\) for the depth-zero Lie
lattice, it gives
\[
  [K_y : K_y \cap K_c] = [L_y : L_y \cap L_c].
\]
In Lean the left side is `K_c.relIndex K_y`, which equals one exactly
when \(K_y \le K_c\). Thus it suffices to find a vector of \(L_y\)
outside \(L_c\). A root occurring on the separating wall provides the
distinguishing coordinate.
