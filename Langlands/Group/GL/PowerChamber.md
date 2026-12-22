# Separating Levi blocks by growth of powers

The statement `BlockShape.PowerChamberStatement` is an elementary matrix
criterion over a field with a Hausdorff ring topology.
It is motivated by the use of central translates in Xu, *On the cuspidal
support of discrete series for p-adic quasisplit Sp(N) and SO(N)*, Appendix C.
Its purpose is to describe an entire chamber using conditions preserved by
conjugation inside the Levi. The criterion can be applied over an extension
field, and the matrices need not be semisimple.

For a fixed ordered block shape choose a nonzero scalar $a_{ij}$ for each
$i<j$. `Decays` at block $i$ and scale $b$ means that every entry in the rows
of that block of $b^k x^k$ tends to zero as $k$ tends to infinity. A block
diagonal matrix $x$ is in `PowerChamber` if, for all $i<j$,

* $x$ decays at block $i$ and scale $a_{ij}$, and
* $x^{-1}$ decays at block $j$ and scale $a_{ij}^{-1}$.

The chamber is stable under conjugation by the block Levi. If $x,y$ are in
the chamber and $xg=gy$, then the invertible matrix $g$ is in the Levi.
For each $x$ in the chamber and each element $v$ in the upper unipotent
radical, $x^k v x^{-k}$ tends to the identity in the general linear group.

On a diagonal matrix, the conditions amount to `PowerBand` for the scalar
in each position. A scalar $d$ in block $i$ must satisfy
$(a_{ij}d)^k\to0$ for every $j>i$ and $(a_{ji}d)^{-k}\to0$ for every $j<i$.
If $xg=gD$ for $x$ in the chamber and $D$ diagonal, each nonzero entry
$g_{pq}$ places $D_{qq}$ in the band for the block of $p$. In particular,
there is a permutation assigning all the diagonal entries to allowed
positions. The assertion concerns general linear conjugators and imposes no
form or determinant condition on that permutation.
