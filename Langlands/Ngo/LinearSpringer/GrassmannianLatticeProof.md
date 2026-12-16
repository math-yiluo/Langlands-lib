# Lattices and affine Grassmannian points for the general linear group

Let $K$ be any field, $O=K[[t]]$ and $F=K((t))$. The theorem
`Langlands.Ngo.LinearSpringer.grassmannianLattice` proves
[`GrassmannianLatticeStatement`](GrassmannianLatticeStatement.md) for every
$n\in\mathbb N$, including $n=0$. The map
$$
 g\,\mathrm{GL}_n(O)\longmapsto gO^n
$$
identifies `Grassmannian K n` with the finitely generated $O$-submodules of
$F^n$ that span $F^n$ over $F$. This is the description of the quotient by
lattices in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §3.1, printed p. 39, in the paragraph following the
formula for $G_v(k)$ (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The proof starts from the [coset model](Points.md) and concerns sets of points.

## Equality of cosets

`mem_standardLattice_iff` characterizes $O^n$ by integrality of each coordinate.
A matrix with entries in $O$ maps $O^n$ into itself, since matrix multiplication
commutes with applying $O\to F$ to the entries. Conversely, `integral_of_map_le`
tests this inclusion on the standard basis vectors. Their images are the columns,
so each entry has a lift to $O$.

For $u\in\mathrm{GL}_n(O)$, applying the inclusion to both $u$ and $u^{-1}$
gives $uO^n=O^n$ (`latticeOf_eq_of_mem`). Conversely, if $a\in\mathrm{GL}_n(F)$
stabilizes $O^n$, so does $a^{-1}$. Lift both matrices to $O$. The lifts are
mutual inverses because the map $M_n(O)\to M_n(F)$ is injective. Thus $a$
belongs to `integralGL K n` (`mem_of_latticeOf_eq`).

By `latticeOf_mul` and `latticeOf_one`, the equality $gO^n=hO^n$ is equivalent
to $g^{-1}h$ stabilizing $O^n$. The stabilizer computation and `QuotientGroup.eq`
now give `latticeOf_eq_iff`.

## Why each image is a lattice

`standardLattice_fg` gives finite generation of the standard lattice as the
image of the finite $O$-module $O^n$. Its image under $g$ is again finitely
generated. Writing out matrix multiplication, `mem_latticeOf_iff` identifies
this image with the $O$-linear combinations of the columns $g_j$. In particular,
each column lies in the image. For $v\in F^n$ the identity
$$
 v=g(g^{-1}v)=\sum_j (g^{-1}v)_j\,g_j
$$
gives the spanning condition in `isLattice_latticeOf`.

## Obtaining a matrix from a lattice

Let $L$ satisfy `Submodule.IsLattice F L`. Since $O$ is a principal ideal
domain with fraction field $F$, `Submodule.IsLattice.free` and
`Submodule.IsLattice.finrank_of_pi` give a free module of rank $n$.
`exists_latticeOf_eq` chooses an $O$-basis $b$ indexed by `Fin n` using
`Module.finBasisOfFinrankEq`. Its vectors in $F^n$ form an $F$-basis $b_F$
by `Module.Basis.extendOfIsLattice`.

For the standard basis $e$, the matrix `e.toMatrix bF` has columns $b_j$
viewed in $F^n$. Its inverse is `bF.toMatrix e` by
`Module.Basis.toMatrix_mul_toMatrix_flip`. These matrices define an element
$g\in\mathrm{GL}_n(F)$. The column description gives $gO^n\subseteq L$,
and the expansion `b.sum_repr` of each vector of $L$ in the basis $b$ gives
$L\subseteq gO^n$.
