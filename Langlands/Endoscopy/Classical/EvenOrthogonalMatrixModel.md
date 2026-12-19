# A matrix model of quasi-split even special orthogonal groups

Let $F$ be a field with $2\ne0$, $m\ge0$ and $d\in F^\times$. The Library module
`Langlands.Endoscopy.Classical.EvenOrthogonal` defines the quadratic space
$H^m\perp\langle2,-2d\rangle$ of AGIKMS §1.2 (`EvenOrthogonal.pairing m d`) on
the coordinates `EvenOrthogonal.Index m`. This module puts the special
orthogonal group of that form inside $\mathrm{GL}_{2m+2}(F)$. In that matrix
group every standard parabolic subgroup of
`Langlands.Endoscopy.Classical.EvenOrthogonalParabolic` becomes a block
subgroup. Flags without a wing are block subgroups directly. Flags with a wing
are block subgroups after a fixed change of basis. The module also builds a
representative of $w_0w_0^M$ for every standard flag, and the maximal unipotent
subgroup with its Whittaker character.

The namespace is `Langlands.Endoscopy.EvenOrthogonal.MatrixModel`.

## Coordinates and the group

The coordinates are `Coord m` $=\{0,\dots,2m+1\}$, numbered as in
`EvenOrthogonal.position`. The left axes are $0,\dots,m-1$. The binary plane is
`mid m` $=m$ and `mid' m` $=m+1$. The right axis $i$ is $2m+1-i$.

- `pairPerm m` exchanges $x$ and $2m+1-x$ off the binary plane and fixes `mid`
  and `mid'`.
- `gramUnit m d` is the monomial matrix with entries $1$ at $(x,2m+1-x)$ off the
  binary plane and the diagonal entries $2$ and $-2d$ on it. It is the Gram
  matrix of `EvenOrthogonal.pairing m d` in this numbering.
- `points m d` is the subgroup of $g\in\mathrm{GL}_{2m+2}(F)$ with
  ${}^tg\,J\,g=J$ for $J=$ `gramUnit m d` and $\det g=1$. This is
  $\mathrm{SO}_{2m+2}$ of discriminant $d$.

This module does not prove that `points m d` corresponds to
`EvenOrthogonal.special m d` under the numbering.

## Flags without wing

A flag of `EvenOrthogonal.StandardFlag m d` has cuts $c$ (a set
$0<e_1<\dots<e_r\le m$) and an optional wing, a square root $r$ of $d$.
`Cuts.widen` views $c$ as cuts of rank $m+1$. The labels
`SplitBC.cutLabel .sp c.widen` are monotone and self-dual, and both coordinates
of the binary plane get label $0$ (`cutLabel_widen_mid`,
`cutLabel_widen_mid'`). `isFormGroup_widen` proves that `points m d` is a
`SelfDualBlocks.IsFormGroup` for these labels and the form $J$. So its
intersections with the block subgroups of the label shape behave as in
`Langlands.Endoscopy.Classical.SelfDualBlocks`.

## Wings

A wing $r$ with $r^2=d$ splits the binary plane. `wingBasis m r hr` is the
change of basis that is the identity off the binary plane. On the plane it
replaces the two coordinate vectors by the isotropic vectors
$\tfrac12e_m+\tfrac1{2r}e_{m+1}$ and $\tfrac12e_m-\tfrac1{2r}e_{m+1}$. These are
`EvenOrthogonal.leftAxis m r m` and `EvenOrthogonal.rightAxis m r m`.
`wingBasis_transpose_mul_mul` proves ${}^tB\,J\,B=$ `splitGram m`, the
antidiagonal matrix of ones. So `isFormGroup_wing` proves that the conjugate
$B^{-1}\,G\,B$ is a form group for the labels of `Cuts.finish c`, the cuts $c$
completed by the cut $m+1$. No coordinate of a completed flag has label $0$
(`cutLabel_finish_ne_zero`).

For every flag `s` the module fixes:

- `cells s`: `c.widen` without wing, `c.finish` with wing;
- `basis s`: the identity without wing, `wingBasis m r` with wing;
- `flagGram s`: `gramUnit m d` without wing, `splitGram m` with wing.

`transportedGram d Q` $={}^tQ\,J\,Q$ is the Gram matrix in the basis $Q$.
`mem_conj_points_iff` proves that $Q^{-1}GQ$ is the fixed point group of that
form, intersected with $\det=1$. `isFormGroup_of s Q` proves that $Q^{-1}GQ$ is
a form group for the labels of `cells s` whenever
`transportedGram d Q = flagGram s`. `semidirect s` proves that the block
parabolic, Levi and unipotent radical of the label shape, conjugated by
`basis s` and intersected with $G$, form a semidirect decomposition
$P=M\ltimes N$.

## The long element

`longMatrix F c` is the monomial matrix $e_y\mapsto
\mathrm{longCoeff}(y)\,e_{\mathrm{longPerm}(y)}$, where `longPerm` reverses the
order of the blocks of the labels of $c$ (`SplitBC.longPermOf`). Its
coefficients are those of `SplitBC.longCoeff .sp`, the long matrix of
$\mathrm{Sp}_{2m+2}$, times the signs `signFix`: $-1$ at the coordinates of
negative label, and $(-1)^k$ at $m+1$ when that coordinate has label $0$, where
$k$ is the number of coordinates of negative label. These signs turn the
symplectic representative into an orthogonal one:

- `twist_longMatrix_widen`: without wing, `longMatrix F c.widen` preserves $J$;
- `twist_longMatrix_finish`: `longMatrix F c.finish` preserves `splitGram m`;
- `det_longMatrix_widen`, `det_longMatrix_finish`: the determinants are $1$ and
  $(-1)^{m+1}$.

When $m$ is even and the flag has a wing, the determinant is $-1$. Then
`swapMatrix m`, the exchange of the two isotropic axes, corrects it.
`turn s` is `swapMatrix m` in that case and the identity otherwise. The
representative is

$$\mathrm{long}(s)=B\,T\,L\,B^{-1},\qquad B=\texttt{basis }s,\ T=\texttt{turn }s,\
L=\texttt{longMatrix }F\ (\texttt{cells }s).$$

`long_mem_points` proves that it lies in $G$. Since $L$ reverses the labels
(`longMatrix_isReversing`), conjugation by $L$ exchanges the unipotent radical
and the opposite radical of the label shape.

## The maximal unipotent subgroup and the Whittaker character

`unipotent m d` is the subgroup of upper unipotent elements of $G$. It is the
unipotent radical of the Borel subgroup that stabilizes the isotropic flag
spanned by the first coordinate vectors. `whittaker m d ψ` is the character
$u\mapsto\psi(u_{0,1}+u_{1,2}+\dots+u_{m-1,m})$, built from the homomorphisms
`coordinate d i` $:u\mapsto u_{i,i+1}$. Its last entry $u_{m-1,m}$ lies in the
first coordinate of the binary plane. It mirrors
`EvenOrthogonal.whittakerSum` of the module
`Langlands.Endoscopy.Outer.EvenWhittakerStatement`, which sums the same entries
in the coordinates `Index m`.

## The domain of the Jacquet integral

The domain of the Jacquet integral of a flag `s` is the set of $n\in G$ with
$\mathrm{long}(s)^{-1}\,n\,\mathrm{long}(s)\in B\bar NB^{-1}$. Since $L$
reverses the labels, this condition says $(BT)^{-1}\,n\,(BT)\in N$.
`mem_upperUnipotent_of_conj` proves that such an $n$ is upper unipotent.

Without wing $BT=1$, and the block unipotent radical is upper unipotent. With a
wing, the proof has three steps.

1. `isMiddleBlock_basis_mul_turn`: $Q=BT$ and $Q^{-1}$ are supported on the
   diagonal and the $2\times2$ block of the binary plane (`IsMiddleBlock`).
2. `mid_entry_eq_zero`: the element $y=Q^{-1}nQ$ is upper unipotent and fixes
   `splitGram m`. Comparing the $(m+1,m+1)$ entries of ${}^ty\,J'\,y=J'$ gives
   $2y_{m,m+1}=0$, so $y_{m,m+1}=0$.
3. `conj_mem_upperUnipotent`: write $y=1+Z$. Then $Z$ is strictly upper
   triangular with $Z_{m,m+1}=0$. Conjugation by a middle block matrix keeps
   this support (`support_conj`), so $n=QyQ^{-1}$ is upper unipotent.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3: §1.2 (the
quasi-split even orthogonal groups, standard parabolic subgroups and the
Whittaker datum), A.3 (the matrix realization and the isotropic axes of a
split binary plane), §§1.7–1.8 (the Jacquet integral and the representative of
$w_0w_0^M$). The block-label description, the sign corrections `signFix` and
the axis exchange `turn` are internal to the Library.
