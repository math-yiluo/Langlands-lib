# Fitting a weighted matrix lattice to a plane level

`planeGramLattice` is the image of `adelicFrameOrder Γ M` under
`gramRows e k` at the finite adeles. Here `e` identifies the rational
algebra with a matrix algebra over a division algebra, and `k` gives a
unit for each row. The matrix map is bijective. Its inverse divides the
rows on the left and then uses the inverse of the extended algebra chart.
The module topologies give continuity in both directions, so the image
of a nonzero level of a stable order is compact and open.

The purpose of `exists_planeGramLattice_bounds` is to meet the two block
bounds in `IsPlaneCongruenceLevel`. Write $J$ for the image at level one
and $P$ for the matrices with entries in the completed coefficient order.
By `exists_plane_lattice_multiple` in both directions choose positive
integers $l,r$ with $lJ\subseteq P$ and $rP\subseteq J$. Whenever $lr$
divides $n$ we have

$$n^2 P\subseteq nlJ\subseteq nP.$$

Indeed, writing $n=lrs$, the left inclusion follows by multiplying the
second bound by $nls$, and the right inclusion by multiplying the first
bound by $n$. Linearity identifies the middle lattice with the image at
level $nl$. This argument allows different stable orders in the two
algebras.
