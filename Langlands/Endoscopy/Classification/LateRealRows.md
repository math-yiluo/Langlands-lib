# Generic constituents at a real place

`LateRealRowsStatement` isolates a local choice in Arthur, *The Endoscopic
Classification of Representations*, proof of Proposition 7.2.1, pp. 398–399.
Arthur chooses the archimedean parameters in relative general position and
allows a choice of quadratic determinant in odd orthogonal rank. Here the
choice concerns the generic factors at **one** real place. Each block in
`Late.realParent` has trivial Arthur factor. The statement does not assert
the existence of cuspidal globalizations or identify any packet.

For each parent of rank $m$, take $\lfloor m/2\rfloor$ planes and $m\bmod 2$
lines. `Late.realKind` gives the planes orthogonal or symplectic type as
specified for the parent. A symplectic parent must have even rank. The line
of an odd orthogonal parent has prescribed sign $\epsilon$ on the nonidentity
component of the real Weil group. In the integer angular exponent convention
of `realRow` (twice the positive infinitesimal weight), orthogonal planes have
positive even weight, symplectic planes have odd weight and lines have weight
zero.

For any natural bound $B$ and injective numbering of the planes across all
parents, `Late.RealRows` requires plane weights above $B$, increasing by more
than $B$ in that order. It records the rank sum, irreducibility and parity
of the individual Weil representations, and the determinant of each formal
sum. `Late.realDet` is the sign $(-1)^{\lfloor m/2\rfloor}\epsilon^{m\bmod 2}$
in orthogonal type and $+1$ in symplectic type. Within each parent the blocks
are distinct. The only possible common block of different parents is the
same line in two odd ranks. This last qualification keeps the prescribed
signs even when several parents have the same line.
