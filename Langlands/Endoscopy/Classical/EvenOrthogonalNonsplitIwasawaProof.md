# Iwasawa decomposition for nonsplit even special orthogonal Jacquet cells

`Langlands.Endoscopy.EvenOrthogonal.MatrixModel.nonsplitIwasawa` proves
[`NonsplitIwasawaStatement`](ClassicalIwasawaStatement.md): for every
`PadicField p` $F$, every $m$, every $d\in F^\times$ without square root in
$F$ and every standard flag $s$ of `points m d`, some subgroup $K$ is a
compact model of `jacquetCell F s` for `standardParabolic F s`. The proof
takes the same $K$ for every flag, the subgroup
[`normModel F m hd`](EvenOrthogonalNormModel.md) of `points m d` of
elements $g$ such that $g$ and $g^{-1}$ map the lattice
$$
L=\texttt{normVectors}\ m\ d\ hd
=\{\,v : v_a\in\mathcal O\text{ for } a\text{ off the binary plane},\ v_{m}^2-d\,v_{m+1}^2\in\mathcal O\,\}
$$
into itself. Here $\mathcal O$ is the valuation ring and $m$, $m+1$ are the
two coordinates `mid m`, `mid' m` of the binary plane. The module
`EvenOrthogonalNormModel` proves that $K$ is compact (`isCompact_normModel`)
and open (`isOpen_normModel`) and contains the long representative of every
flag (`long_mem_normModel`). This file proves the remaining field, the
factorization $g=pk$ with $p$ in the standard parabolic and $k\in K$.

## The form

`gramForm m d` is the symmetric bilinear form $B$ with Gram matrix
`gramUnit m d`, built with `epsilonFormOf` for the identity involution and
sign $1$. With `halfPair m x y` $=\sum_{a<m}x_a\,y_{\bar a}$, where
$\bar a$ is the partner `a.rev` of $a$, the form splits as (`gramForm_eq`)
$$
B(x,y)=\texttt{halfPair}(x,y)+\texttt{halfPair}(y,x)
+2\,(x_my_m-d\,x_{m+1}y_{m+1}),
$$
so $B(x,x)=2\,(\texttt{halfPair}(x,x)+x_m^2-d\,x_{m+1}^2)$
(`gramForm_self`). An element of $GL$ lies in the orthogonal group of
`gramUnit m d` exactly when it preserves $B$ (`mem_ofForm_iff_gramForm`), and
then its determinant is $\pm1$ (`det_eq_one_or_of_mem_ofForm`). The diagonal
matrix `planeSign`, with $-1$ at `mid' m` and $1$ elsewhere, preserves $B$,
has determinant $-1$ and fixes every coordinate vector other than
$e_{m+1}$. Pairing a coordinate vector off the plane gives
$B(e_a,x)=x_{\bar a}$ (`gramForm_single_left`, `gramForm_single_right`).

`flagCoordinates m d` packages `points m d`, its inclusion in $GL$ and $B$
as `IsotropicFlagCoordinates` with the $m$ isotropic axes $e_0,\dots,e_{m-1}$
(where $B(e_i,x)=0$ exactly when $x_{\bar i}=0$), the input to the flag reduction
of [`IsotropicFlagReduction`](IsotropicFlagReduction.md).

## Integrality

On $L$ the form is integral (`gramForm_mem`): the two `halfPair` terms are
sums of products of integral coordinates, and the plane term is integral by
`normPlane.pairing_mem` of `EvenOrthogonalNormLattice`. Integral multiples
of vectors in $L$ and the coordinate vectors $e_a$ off the plane lie in $L$.

For vectors $u,t$ with $B(u,u)=B(t,t)$ and $B(u,u-t)\ne0$, the reflection
`chordMatrix` of `EpsilonHermitian.Chord` preserves $B$ and maps $u$ to $t$.
It sends $x$ to $x-B(x,u-t)\,B(u,u-t)^{-1}(u-t)$. When $u,t\in L$ and
$B(u,u-t)=-1$, it therefore maps $L$ into itself
(`chordMatrix_mem_normEndomorphisms`). For isotropic $u,t\in L$ with
$B(u,t)=1$ this holds for the chord and for its inverse, the chord from $t$
to $u$. If moreover $u_{\bar j}=t_{\bar j}$ for the first $n$ axes $j$, the
chord fixes $e_j$ for those $j$, so it preserves the flag of the first $n$
columns. `chord_mem_stepGroup` records this as membership in `stepGroup m hd n`,
the isometries of $B$ that are units of the stabilizer `normEndomorphisms`
of $L$ and lie in `initialFlag F _ n`. `planeSign` lies in every `stepGroup`
(`planeSign_mem_stepGroup`).

## One step of the flag reduction

`ReducesLines` asks, for an axis $i<m$ and a nonzero isotropic vector $z$
with $z_j=z_{\bar j}=0$ for all $j<i$, for an element $k$ of $K$ preserving
the flag of the first $i$ columns with $(kz)_j=0$ for all $j>i$. The
theorem `reducesLines` provides it in three steps.

1. **Normalization** (`exists_normalized`). Some coordinate of $z$ off the
   plane is nonzero: otherwise $\texttt{halfPair}(z,z)=0$ and $B(z,z)=0$ give
   $z_m^2=d\,z_{m+1}^2$, which forces $z_m=z_{m+1}=0$ since $d$ has no square
   root, so $z=0$. Choose such a coordinate $p$ of largest valuation. Since
   $z_j=z_{\bar j}=0$ for $j<i$, both $p$ and $\bar p$ lie at or after $i$.
   Then $v=z_p^{-1}z$ has integral coordinates off the plane, $v_p=1$, and
   $v_m^2-d\,v_{m+1}^2=-\texttt{halfPair}(v,v)$ is integral because $v$ is
   isotropic, so $v\in L$.
2. **Moving $v$ to $e_i$** (`exists_move`). At most three chords between
   isotropic vectors of $L$ with pairing $1$, each agreeing with the next at
   the partners of the first $i$ axes, carry $v$ to $e_i$ inside
   `stepGroup m hd i`:
   * if $p=\bar i$: the chord $v\to e_i$, since $B(v,e_i)=v_{\bar i}=1$;
   * if $p=i$: the chords $v\to e_{\bar i}\to e_i$;
   * otherwise: the chords $v\to e_{\bar p}\to e_p+e_{\bar i}\to e_i$. The
     middle vector is isotropic, lies in $L$, and pairs to $1$ with its two
     neighbours because $p\ne i$ and $p\ne\bar i$.

   `stepGroup_trans` composes the steps.
3. **Determinant.** The product $g$ has determinant $\pm1$. If it is $-1$,
   replace $g$ by `planeSign`$\cdot g$, which still maps $v$ to $e_i$ because
   $i$ is not the plane coordinate `mid' m`. The resulting $k$ has
   determinant $1$, so it lies in `points m d` and in $K$, and
   $kz=z_p\,e_i$ vanishes after $i$.

## The standard parabolic

`mem_standardParabolic` shows that an element of `points m d` whose entries
$(i,j)$ with $j<i$ vanish whenever $j<m$ or $\bar i<m$ lies in
`(standardParabolic F s).P`. A flag of `points m d` has no wing, since a wing
would be a square root of $d$. Its standard parabolic is then the
`parabolic` of the cut labels of `c.widen`, with trivial conjugating basis,
and `mem_parabolic_iff` reduces membership to block upper triangularity for
the monotone labels `cutLabel`. An entry $(x,y)$ that this requires to
vanish has a smaller label at $y$ than at $x$, hence $y<x$. If neither $y<m$
nor $\bar x<m$, then $y=m$ and $x=m+1$, but these two plane coordinates have
the same label (`cutLabel_widen_mid`, `cutLabel_widen_mid'`). So the
hypothesis covers every such entry.

## Assembly

`compactModel_normModel` shows that `normModel F m hd` is a compact model of
`jacquetCell F s` for `standardParabolic F s`. Compactness, openness and long
membership come from `EvenOrthogonalNormModel`. The Iwasawa field is
`ReducesLines.factor_of_entries` of `IsotropicFlagReduction` applied to
`reducesLines` and `mem_standardParabolic`. That theorem reduces the first
$m$ columns of $g$ one at a time by elements of $K$ and produces the
factorization $g=pk$. `nonsplitIwasawa` takes $K=$ `normModel F m hd`.

## Relation to the integral model

For a flag $s$ of `points m d` the conjugating basis is the identity, so
[`integralModel F s`](EvenOrthogonalJacquetCell.md) is the stabilizer in
`points m d` of the standard lattice $\mathcal O^{2m+2}$. It is a subgroup of
the same kind as `normModel`, for a different lattice. Off the binary plane
$L$ and $\mathcal O^{2m+2}$ have the same coordinates. In the plane $L$ has
the norm-integral pairs `normPlane d`, the pairs $(x,y)$ with
$x^2-dy^2\in\mathcal O$, in place of $\mathcal O^2$.

The two models agree when the plane lattices do.

* `mem_normVectors_iff_of_normPlane` and
  `mem_normEndomorphisms_iff_of_normPlane`: if the norm-integral pairs are
  exactly $\mathcal O^2$, then $L=\mathcal O^{2m+2}$ and a matrix preserves
  $L$ exactly when its entries are integral.
* `normModel_eq_integralModel`: under the same hypothesis,
  `normModel F m hd = integralModel F s` for every flag $s$.
* `compactModel_integralModel`: consequently `integralModel F s` is then
  itself a compact model of `jacquetCell F s` for `standardParabolic F s`.
* `normPlane_iff_of_residue` gives a sufficient condition: $d\in\mathcal O$,
  and every integral pair $(x,y)$ with $x^2-dy^2$ in the maximal ideal has
  both coordinates in the maximal ideal.
  `compactModel_integralModel_of_residue` combines it with the previous
  theorem.

The residue condition holds, for example, when $p$ is odd and $d$ is a unit:
by Hensel's lemma $d$ is then not a square modulo the maximal ideal. It fails
when $d$ lies in the maximal ideal, as the pair $(0,1)$ shows. For $d$ a
uniformizer times a unit the plane lattices still coincide, because $x^2$ and
$dy^2$ then have valuations of different parity. This file proves none of
these examples. In general the plane lattices differ, so the proof uses $L$
for every $d$:

* for $F=\mathbb Q_2$ and $d=5$, the pair $(1/2,1/2)$ is norm-integral;
* if $d$ is not integral, then $(0,1)$ is not norm-integral.

## Origin

The statement and the groups follow Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3 (`agikms-2410-13504-v3-pdf`), as
recorded in [`ClassicalIwasawaStatement`](ClassicalIwasawaStatement.md). The
lattice $L$ is the standard maximal lattice of the quasi-split even orthogonal
space, as described on the page of
[`EvenOrthogonalNormModel`](EvenOrthogonalNormModel.md). The column-by-column
reduction by integral reflections in this file is an elementary argument
written for the Library's matrix model.
