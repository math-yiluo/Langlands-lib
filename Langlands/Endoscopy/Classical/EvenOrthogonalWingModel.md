# The compact model of a split even orthogonal flag

Let $F$ be a $p$-adic field with valuation ring $O$, and let $G$ be the matrix
model `EvenOrthogonal.MatrixModel.points m d` of the quasi-split special
orthogonal group $\mathrm{SO}_{2m+2}$ of discriminant $d$. Suppose $d=r^2$ for
some $r\in F$. The wing basis of $r$ (`wingBasis m r`) is the identity off the
binary plane (the coordinates $m$ and $m+1$) and replaces the two plane
coordinate vectors by the isotropic vectors $(1/2,\,1/(2r))$ and
$(1/2,\,-1/(2r))$. Its lattice $\mathrm{wingBasis}\cdot O^{2m+2}$ has
stabilizer `integralModel F ⟨c, some r⟩` in $G$.

`wingModel F s r` is the stabilizer used for the flag `s` when the
discriminant is split: the integral model of the flag with the cuts of `s`
and the wing of `s`, or the chosen wing `r` when `s` has none. By definition
it is `integralModel F ⟨s.cuts, some (s.wing.getD r)⟩`, the subgroup in
`EvenOrthogonal.MatrixModel.SplitIwasawaStatement`. The module proves:

- `isOpen_wingModel` and `isCompact_wingModel`: it is open and compact. These
  are `isOpen_integralModel` and `isCompact_integralModel`.
- `long_mem_wingModel`: it contains the long representative
  `(jacquetCell F s).long` of every flag `s`.

## Proof of long membership

For a flag with a wing, `wingModel F s r` is the integral model of `s`, which
contains the long representative by `long_mem_integralModel`.

For a flag without wing the long representative is the monomial matrix
`longMatrix F c.widen`. Both plane coordinates have label zero
(`cutLabel_widen_mid`, `cutLabel_widen_mid'`), and the long permutation fixes
exactly the coordinates of label zero (`longPerm_eq_self_iff`). So the
representative fixes both plane coordinates, and its coefficients are signs
(`longCoeff_eq_or`). The structure `IsPlaneSigned σ c` records these three
facts. By `isPlaneSigned_longMatrix_widen` the long matrix satisfies them,
and by `IsPlaneSigned.symm` the inverse of such a monomial matrix satisfies them too
(`monomial_inv_eq` computes the inverse).

`wingConj_apply` writes the entry $(x,y)$ of
$W^{-1}MW$, with $W$ the wing basis, as the coordinate $x$ of
$\mathrm{wingInvMap}(M\cdot\mathrm{wingMap}(e_y))$. Let $M$ be a monomial matrix with signs $\varepsilon_1,\varepsilon_2$ at
the two plane coordinates. On the plane, $W^{-1}MW$ sends $(v_m,v_{m+1})$ to
$$
\Bigl(\varepsilon_1\tfrac{v_m+v_{m+1}}{2}+\varepsilon_2\tfrac{v_m-v_{m+1}}{2},\;
\varepsilon_1\tfrac{v_m+v_{m+1}}{2}-\varepsilon_2\tfrac{v_m-v_{m+1}}{2}\Bigr),
$$
which is $\varepsilon_1(v_m,v_{m+1})$ if $\varepsilon_1=\varepsilon_2$ and
$\varepsilon_1(v_{m+1},v_m)$ otherwise. Off the plane it permutes the
coordinates with signs. Hence every coordinate of the image of $v$ is $\pm$ a
coordinate of $v$ (`wingConj_monomial_eq`). Applied to the coordinate vectors this shows
that all entries of $W^{-1}MW$ lie in $\{-1,0,1\}$
(`wingConj_monomial_apply_mem`). The same holds for its inverse
$W^{-1}M^{-1}W$, so $W^{-1}MW$ lies in $\mathrm{GL}_{2m+2}(O)$, or over any subring,
by `wingConj_monomial_mem`. With $M$ the long matrix this is the
membership of the long representative in the integral model of the wing $r$.

## Origin

The argument is internal and elementary. The groups, flags and long
representatives are those of `EvenOrthogonalMatrixModel` and
`EvenOrthogonalJacquetCell`, following Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §1.2 (Groups) and §A.3 (Groups and
splittings), for the groups and their splittings. Using a single wing lattice for every flag
reflects the choice in `SplitIwasawaStatement`: a flag without wing uses any
splitting of the plane.
