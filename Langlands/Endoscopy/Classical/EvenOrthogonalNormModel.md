# The compact model of a nonsplit even orthogonal flag

Let $F$ be a $p$-adic field with valuation ring $O$, and let $G$ be the matrix
model `EvenOrthogonal.MatrixModel.points m d` of the quasi-split special
orthogonal group $\mathrm{SO}_{2m+2}$ of discriminant $d$. Its Gram matrix
`gramUnit m d` pairs the coordinates $y$ and $\bar y$ off the binary plane
with coefficient $1$, and has the coefficients $2$ and $-2d$ at the two plane
coordinates $m$ and $m+1$. So half of $v^{\mathsf T}\,\mathrm{gramUnit}\,v$ is
$\sum x_yx_{\bar y}+x_m^2-dx_{m+1}^2$, the first sum over pairs of coordinates
off the plane. Suppose $d$ has no square root in $F$. Then the plane is
anisotropic and every standard flag of $G$ has no wing.

## The lattice

`normVectors m d hd` is the additive subgroup of $F^{2m+2}$ of the vectors $v$
with

- $v_y\in O$ for every coordinate $y$ off the plane, and
- $(v_m,v_{m+1})$ in `normPlane d`, that is $v_m^2-dv_{m+1}^2\in O$.

It is closed under addition by `normPlane.add_mem`, which uses the
hypothesis on $d$. The module proves two bounds:

- `exists_smul_mem_normVectors`: some nonzero $a$ gives $a\cdot w\in$
  `normVectors` for every $w\in O^{2m+2}$. Take $a=1$ if $d\in O$ and
  $a=d^{-1}$ otherwise.
- `exists_mul_mem_of_mem_normVectors` (assuming $2\neq0$): some nonzero $b$
  makes every coordinate of $b\cdot v$ integral for every $v$ in
  `normVectors`. Take $b=2d$ if $d\in O$ and $b=2$ otherwise. For a plane
  vector $(x,y)$ with $x^2-dy^2\in O$, `normPlane.trace_mem` gives $2x\in O$.
  It gives $2dy\in O$ when applied to $(dy,x)$, whose norm is
  $-d(x^2-dy^2)$. When $d\notin O$ it gives $2y\in O$ when applied to
  $(y,xd^{-1})$, whose norm is $-d^{-1}(x^2-dy^2)$.

The first bound shows `normVectors` is a neighbourhood of $0$. So it is open
and, as a subgroup, closed (`isOpen_normVectors`, `isClosed_normVectors`).

## The stabilizer

`normEndomorphisms m d hd` is the submonoid of matrices $X$ with
$Xv\in$ `normVectors` for every $v$ in `normVectors`. The two bounds give:

- `mulVec_mem_normVectors_of_small`: if every entry of $E$ lies in
  $abO$, then $E$ maps `normVectors` into itself. Write $Ev=a\cdot w$ with
  $w_x=\sum_y\bigl((ab)^{-1}E_{xy}\bigr)(bv_y)\in O$.
- `isOpen_normEndomorphisms`: for $X$ in the submonoid, every $Y$ with
  $Y-X$ in $abO$ entrywise is in it, since $Yv=Xv+(Y-X)v$.
- `isCompact_normEndomorphisms`: the submonoid is closed, an intersection
  of preimages of the closed lattice. If $X$ lies in it, then $X(ae_j)$ lies
  in `normVectors`, so $abX_{ij}\in O$. So the submonoid lies in the compact
  set $(ab)^{-1}M_{2m+2}(O)$.

`normModel F m hd` is the subgroup of $G$ of the elements $g$ with $g$ and
$g^{-1}$ in `normEndomorphisms`, that is the stabilizer of the lattice
`normVectors` in $G$. It is open (`isOpen_normModel`, through
`Submonoid.isOpen_units`) and compact (`isCompact_normModel`, through
`Submonoid.units_isCompact` and the closedness `isClosed_points` of $G$).

## Long membership

`long_mem_normModel` proves that the long representative
`(jacquetCell F s).long` lies in `normModel F m hd` for every standard flag
`s`. A flag with a wing would give a square root of $d$. For a flag without
wing the long representative is the monomial matrix `longMatrix F c.widen`.
By `isPlaneSigned_longMatrix_widen` it is a signed permutation fixing both
plane coordinates (`IsPlaneSigned`). Such a matrix maps `normVectors` into
itself (`monomial_mem_normEndomorphisms`): off the plane it permutes the
coordinates up to sign, and on the plane it changes signs, which preserve
$x^2-dy^2$. By `monomial_inv_eq` and `IsPlaneSigned.symm` the inverse is a
matrix of the same kind (`monomial_mem_units_normEndomorphisms`).

## Origin

The lattice $O^m\oplus M\oplus O^m$, with $M$ the maximal integral lattice of
the anisotropic plane, is the standard maximal lattice of a quasi-split even
orthogonal space. The groups, flags and long representatives are those of
`EvenOrthogonalMatrixModel` and `EvenOrthogonalJacquetCell`, following Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.2
(Groups) and §A.3 (Groups and splittings). The bounds and the compactness
argument are internal. This module does not prove the Iwasawa factorization
$G=P\cdot$`normModel`.
