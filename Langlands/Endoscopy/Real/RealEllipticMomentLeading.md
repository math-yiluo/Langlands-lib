# Leading terms of the moment matrix

Let $Q$ be `momentMatrix k` for strictly decreasing positive $k$. Write $Q^\dagger$ for the transpose relative to the pairing of opposite axes. In `EllipticCorner`, `gram` and `frequencyForm` are the two matrices
$$
G=Q Q^\dagger,\qquad T=Q\operatorname{diag}(\lambda/(4m))Q^\dagger,
$$
where $\lambda$ is `EllipticAxes.frequency k`. The second definition uses `scaled k`, and the proof distributes the Killing normalization through the frequency. These are row pairings, so the definitions make sense before imposing an isometry condition on $Q$.

## Entries of nonpositive grade

`gram_raises` says that $G-1$ has strictly positive grade. Apply `momentMatrix_pair` with power zero to rows $i$ and $j^{\mathrm{swap}}$ when $r_i\le r_j$, writing $r$ for the grade. At unequal grades both terms vanish. At equal grades the signs from the cyclic part combine to $(-1)^{|r_j|}$, and the product of row scales gives a total contribution of one for a nonzero grade. Such a grade has only one axis. At grade zero the cyclic part contributes $1/2$ to every entry of the two by two block. The extra direction adds $1/2$ on the diagonal and subtracts $1/2$ off it.

## Entries of negative grade

`frequencyForm_leading` identifies $T_{ij}$ with the entry of `matrix (nilpotent m)` whenever $r_i<r_j$. Apply the same moment formula with power one. The extra direction contributes zero. The cyclic part vanishes unless $r_i=r_j-1$. In that case the scales and signs yield $1$ for positive $r_j$ and $-1$ otherwise, before the common normalization. These are precisely the entries computed by `lowering_entry` in `RealEllipticTripleProof`. `nilpotent_zero_below` gives the vanishing from `EllipticTriple.lowering_zero` away from grade $-1$ with explicit indices.
