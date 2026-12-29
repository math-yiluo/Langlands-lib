# The moving dimension of the signed torus

Let $E/F$ be a finite extension in characteristic zero with involutive
$F$-automorphism $\sigma$, allowing $\sigma=1$. Write $S$ for the signed
adjoint on $(n+1)$-by-$(n+1)$ matrices. Let $i$ identify $T$ with the
skew space $S v=-v$, let $d_x$ act by commutator with $i(x)$ in these
coordinates, and take $i(z)$ to be the opposite unit shift. Inside the
space $S v=v$, write $X$ for the strictly upper triangular part and
$Y$ for the lower triangular part, including the diagonal.

`SignedTorusDimensionStatement` gives the identity of $F$-dimensions

$$
(n+1)[E:F]=\dim\ker d_z+(\dim Y-\dim X).
$$

This is an internal dimension calculation for the signed discriminant.
The left side is the dimension of the diagonal matrices, also the full
[torus rank](SignedTorusRank.md) at a regular norm. A regular skew
diagonal has the same skew centralizer dimension as the shift by the
[cyclic basis comparison](SignedCyclic.md). The other diagonal summand
is accounted for by subtracting the transpose of $X$ from $Y$. This
uses the [triangular splitting](SignedSplitting.md) for the differential
of the twist.
