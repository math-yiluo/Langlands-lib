# Haar measures in the translated height decomposition

Arthur, *The endoscopic classification of representations*, §3.1, printed
pp. 128–129 (`arthur-2013-endoscopic-classification`, SHA-256
`a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`),
describes the measure choice in the discrete trace formula by a Haar measure
on $G^0(\mathbb A)/A^+_{G,\infty}$. He also relates a more general central
datum $X_G$ to this one by matching central quotient volumes. Here we use
the positive split centre version only.

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, VI.1.3, printed p. 595 and X.5.1, pp. 1204–1206
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`),
fix Haar measures on the real height spaces, with compatibility under
conjugation and decomposition along Levi subspaces. Giving the dual
invariant-character lattice covolume one is their Tamagawa option. The
comparison below works one group at a time, for any choice of its measure.

## Translation in the spectral coordinates

`HeightMeasureStatement` uses `NormalizedDiscrete.Datum` over a number
field for the connected reductive group $G$ (Arthur's $G^0$). Write
$H=G(\mathbb A)$, $A$ for the fixed-height coordinates, $z$ for
`Datum.lift` into the positive split centre, and $h$ for the projected
height including the translation by the datum's origin. The section has
$h(gz(x))=h(g)+x$. In particular, each coset modulo $z(A)$ has a unique
representative with $h=0$. This realizes the quotient in zero-height
coordinates even if the origin is shifted. The identification of the
lifted subgroup with the fixed positive centre uses preservation of the
centre by the twist, as in `ProjectedHeightStatement`.

Take the reference adelic measure $dg_0$ to be `Measure.haar`, and the
reference height measure $dx_0$ to be inner product volume. Use any
`Slice B` with measure $ds_0$ for these choices. Existence is given by
`NormalizedDiscrete.nonempty_slice`. For Haar measures $dg$ on $H$ and
$dx$ on $A$ write $a,b$ for their respective Haar scalar factors relative
to $dg_0,dx_0$. The statement gives $a,b>0$ and the identities
\[
 z_*dx=b\,z_*dx_0,\qquad
 (g\mapsto(gz(h(g))^{-1},h(g)))_*dg=((a/b)\,ds_0)\otimes dx.
\]
An s-finite measure $ds$ on $H$ is concentrated on the zero fibre and
satisfies $\mathrm{mult}_*(ds\otimes z_*dx)=dg$ if and only if
$ds=(a/b)\,ds_0$. Thus the quotient Haar choice in these coordinates
is determined once the two input measures are fixed. At the identity
twist with unshifted origin this uses the ordinary zero-height subgroup.
The statement does not assign a Tamagawa normalization to `Measure.haar`.
