# The split orthogonal plane as a GL factor

The product description of Levi data in AGIKMS, §§1.7 and 2.5, has a
special feature for split $\mathrm{SO}_{2m+2}$. When the cuts $c$ end
at $m$, the residual group is a split $\mathrm{SO}_2$. It gives one
more general linear factor of width one. This includes $m=0$, with
no preceding blocks. The following coordinate calculation makes that
identification on the original Levi and keeps its zero group in the
temperedness hypothesis.

`splitEvenPair` uses the original flag with cuts `c.widen`.
`splitEven_levis_eq` proves equality of its Levi subgroup with the
subgroup for `c.finish`, which adds the cut at $m+1$. Completion moves
each nonzero label one step away from zero and separates the two
coordinates with label zero. Thus the only extra equations for block
diagonality are the vanishing of the two off-diagonal entries in the
plane. Using `evenLeviEquiv` to read the middle block, the proof gets
these equations from `evenSO_plane_apply_of_ne`, which uses the special
orthogonal condition. This argument concerns the special orthogonal
group and does not imply the corresponding equality for the full
orthogonal group.

`planeProductEquiv` uses the completed block matrix `wingMatrix` to give
a topological group isomorphism from the product to the original Levi.
The new index `planeEnd` has start $m$ and width one. Its determinant
is exactly the entry at `(mid m, mid m)` of the ambient matrix, by
`planeProductEquiv_det`. The identity $g^*g=1$ for elements of the
maximal compact subgroup restricts to the same identity on every GL
block by `planeProduct_compact`.

Over $\mathbb R$ and $\mathbb C$, `planeProduct_exists_realProductParameter`
and `planeProduct_exists_complexProductParameter` apply the factorization
in `ArchimedeanGLProduct` with this compactness property. They take an
irreducible unitary Hilbert representation tempered for a Haar measure on
the original zero group and assume `TemperedGLParameterStatement`. They
give a completed Hilbert product model with irreducible unitary tempered
factors and bounded real Weil matrices or complex character lists,
respectively. In particular the last factor is treated by the GL
correspondence on the same footing as the others.
