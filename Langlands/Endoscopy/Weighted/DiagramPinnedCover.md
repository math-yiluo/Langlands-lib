# Covering roots from the pinned maps of the diagram

`DiagramRootCover.ofPinned` constructs the [covering root correspondence](DiagramRootCover.md)
from the two [pinned derived covers](DiagramLieCover.md) on the barred
side. This is an internal compatibility calculation for the coroot
formulas of Waldspurger, *L’endoscopie tordue n’est pas si tordue*,
§§3.3 and 3.5. It assumes the folding formulas and the centralizer root
list. The table must be indexed using indivisible restricted roots,
with the actual minimal periods of the twist.

`multipliable` checks the case of each row. In the minus case of type 2,
the barred root is twice the restriction. The centralizer root list
realizes this double as a restriction. Otherwise the barred root is the
restriction itself. Pair it with its coroot and use the single-root
folding formula. The result is $2=m v$, where $v$ is the value of the
ambient root on its orbit sum of coroots, and $m$ is two for a
multipliable restriction and one otherwise. Pairing the second covering
root with its coroot gives $2=m'v$ by the two formulas of the table,
where $m'$ is the product of `firstCorootFactor` and `normFactor`.
These equalities give the desired criterion since among the remaining
cases only type 1 has $m'=1$.

The ambient covering map supplies the index bijection, root pullback
and coroot pushforward. The second covering map supplies the other
coroot formula after applying the lattice equivalence `C.h`. The root
chart gives the norm character and period relation for every selected
representative. Together with `multipliable` this gives the row field
of `DiagramRootCover`.
