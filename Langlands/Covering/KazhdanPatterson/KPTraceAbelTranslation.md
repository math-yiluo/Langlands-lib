# Translation of real Abel pairs by positive scalars

Write $a=(s,\ldots,s)$ for a constant log diagonal and let $D$ be a real
spin cover. The translation `RealTriangularLift.scalarTranslate` sends
$f(g)$ to $f(e^s I g)$. The accompanying translation upstairs sends
$u(y)$ to $u(D.\mathrm{lift}(2a,1)y)$. The theorem `IsAbelPair.translate`
shows that these operations preserve a real Abel pair.

The lifted scalar commutes with every element. For a fixed $g$, the two
orders of multiplication define continuous lifts of the same function
of $s$ and agree at zero. Uniqueness of lifts proves equality. Thus the
translations preserve the prescribed symmetries. The lifted scalar has
positive determinant, so the support requirement is preserved as well.

Put $W(t)=\prod_{i<j}e^{t_i}$ and $d(t)=\sqrt{(\prod_i e^{t_i})^{m-1}}$.
The strict upper positions are counted by $\binom{m}{2}$, so $W(a)=d(a)$.
For any triangular lift $D$ and any function $u$, converting upper entries
to unipotent coordinates and using the multiplication law gives
$$
 \int u(D.\mathrm{entry}(a+t,z))\,dz =
 W(a)\int u(D.\mathrm{lift}(a,1)D.\mathrm{entry}(t,z))\,dz.
$$
Apply this to both sides of the Abel pair identity at $a+t$. Since
$d(a+t)=d(a)d(t)$ and $W(2a)=W(a)^2$, the common positive factor $d(a)^2$
cancels.

At a real place, `realAbelTransfer_of_match` reduces `RealAbelTransfer`
to `kpTracePlaceMatch` for arbitrary Abel pairs at the indicated star
coordinate. Apply the assumed comparison to the translated pair with
$s=\log|b|$ for each scalar $b$. The two translation formulas of
`KPTraceRealScalarLog` identify the arguments exactly.
