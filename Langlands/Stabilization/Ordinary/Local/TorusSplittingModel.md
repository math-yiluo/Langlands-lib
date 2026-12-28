# Preserving a local extension while splitting a global torus

Let $E/F$ be a finite Galois extension of number fields, $v$ a finite
place of $F$ with unique prolongation $w$ to $E$, and $T$ a torus over
$F$ split over $E_w$. The torus in `TorusSplittingModelStatement` is a
commutative group scheme whose underlying group scheme satisfies `IsTorus`.

There are number fields $K/F$ and $L$ containing both $K$ and $E$ over $F$
with $L=KE$, $L/K$ Galois and $[L:K]=[E:F]$, such that $T_L$ splits.
Furthermore, there is a place $t$ of $K$ above $v$ with a unique prolongation
$q$ to $L$, lying over $w$, such that both natural maps $F_v\to K_t$ and
$E_w\to L_q$ are bijective. This is the `FullCompletion.IsCopy` condition.
The base extension $K/F$ need not be Galois.

This is the field enlargement step in Arthur, *A stable trace formula III*,
§7, proof of Lemma 7.2, p. 99, before (7.5), with a compositum description
of the upper field. One can take a finite Galois splitting field $N/F$
containing $E$, take $K$ to be the decomposition field of a place over $v$
in $N$, and descend splitting from $N$ to $KE$ using the specified local
splitting. The torus over $F$ is given here. The assertion concerns the
fields and does not construct the ambient quasisplit group or its torus.
