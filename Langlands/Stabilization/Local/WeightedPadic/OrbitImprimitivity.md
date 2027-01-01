# Evaluation at a coset by clopen cutoffs

This is an internal smooth imprimitivity argument for the compact base of a
cell in [GradedMackeyCells](GradedMackeyCells.md). Let $P$ be a subgroup of
a nonarchimedean group $G$ and suppose $G=PK$ with $K$ compact. A `Patch`
is a clopen left $P$-invariant set. `Cuts` encodes the action of indicators
of patches on a complex representation $V$ of $G$, with the intersection,
union, empty set and whole space laws and compatibility with right translation.

The fiber is the quotient by vectors killed by some cutoff around the
identity coset. Intersections show these vectors form a submodule and
translation gives the fiber an action of $P$. Write $e$ for the quotient map.
If $e(\rho(x)v)$ vanishes for every $x$, some cutoff around each $x$ kills
$v$. Compact induction on subsets of $K$, using the union formula, gives
one cutoff containing $K$ that kills $v$. Left invariance makes it the
whole space. This proves `Cuts.separates`.

For smooth $V$, every locally constant covariant function into the fiber
is the section of some $v$ (`Cuts.lifts`). The agreement set with any
particular section is a patch. Two partial lifts glue by cutting their
difference down to the agreement set of the first. Every point admits a
local lift by surjectivity of $e$ and translation. Compactness again
suffices to glue. On open-subgroup invariants the unique lifts give a
linear injection of fixed sections into fixed vectors in $V$. Thus the
smooth induction of the fiber is admissible if $V$ is admissible, assuming
weak local compactness. `Induction.isAdmissible_of_smoothInduced` then
gives `Cuts.admissible` on the fiber itself.
