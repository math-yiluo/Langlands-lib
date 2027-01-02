# Elliptic dual subgroups for split PGL₂ and its torus

`Langlands.Stabilization.Descent.pgl2Endoscopy` proves
[`PGL2EndoscopyStatement`](PGL2Endoscopy.md). Write $H$ for `X.L.dual`,
$H'$ for `D.datum.dual` and $s$ for `D.datum.s`. Both conclusions about
these groups are equalities of subgroups of the given complex matrix group.

## The global cocycle in the split case

Put $c=$ `D.cocycle`. The field `D.cocycle_eq` identifies $c$ with the
conjugation cocycle, so `D.datum.isCocycle` gives continuity, centrality of
the values and the cocycle law. Under `SplitDual` the ambient L-group
contains $(1,w)$ for every $w$. Applying the law at this lift gives
$c(xy)=c(x)c(y)$. The same lift exists in the pullback at each finite
place. Evaluating `D.locallyCohomologous` there makes the coboundary
factor $zz^{-1}=1$. Since `X.a` is trivial, $c$ restricts to one on each
local Weil group.

Every elementary transvection has determinant one and hence lies in $H$.
By `Matrix.mem_range_scalar_of_commute_transvectionStruct`, a matrix
commuting with all of them is scalar. Thus `central_scalar` gives
$c(w)=r(w)I$ with $r(w)$ the upper left entry. The determinant condition
gives $r(w)^2=1$. In `split_cocycle` we view $r$ as a map to
$\mathbb C^\times$. It is continuous by continuity of the entry and the
embedding of the units into $\mathbb C$, and multiplicative by injectivity
of the scalar matrix map.

The lemma `detect` transports this character to the arithmetic Weil group
using `WeilModel.identify`. For each finite place, `WeilModel.finite` gives
a local identification for which the composite with localization and the
global identification is a local Weil map. Apply the degree-one part of
`Ordinary.Local.permutationWeilDetection` at the bottom finite Galois layer,
using the single coordinate indexed by `Unit` and trivial actions. The
local restrictions are one at every finite place, so the local neutrality
condition holds with witness one. The resulting global neutral class has
values $a^{-1}a=1$ because the action is trivial. Evaluating the coordinate
and transporting back gives $r(w)=1$, hence $c=1$ even without ellipticity.

## A curve in the fixed centre

By the conjugation equation and $c=1$, every $(g,w)$ in `D.datum.group`
has $gs=sg$. To apply ellipticity, `split_dual` uses the real curve

$$
a=\tfrac12\operatorname{tr}(s),\qquad Y=s-aI,\qquad f(t)=\exp(tY).
$$

The trace of $Y$ vanishes in degree two. Thus $f(t)$ has determinant one by
`Shimura.det_exp_eq_one_of_trace_eq_zero`. Every matrix commuting with $s$
commutes with $Y$ and with $f(t)$. The continuous image $f(\mathbb R)$
contains the identity. This gives two component inclusions.

1. The image lies in the centralizer of $s$ in $H$. Therefore it lies in
   its identity component $H'$ by `EndoscopicDatum.mem_dual_iff`.
2. Every $(f(t),1)$ commutes with the whole datum group. Thus the image
   lies in the identity component of the fixed centre of $H'$.
   `EndoscopicDatum.IsElliptic` places this component in the centre of $H$.

For each $g\in H$, differentiating $gf(t)=f(t)g$ at zero gives $gY=Yg$
by `LinearLieGroup.commute_of_forall_commute_exp`. Adding back $aI$ gives
$gs=sg$. This argument needs no choice of eigenvectors.

## Equality of the dual subgroups

Once $s$ commutes with $H$, the whole connected group $H$ lies in the
identity component of the centralizer. The lemma `full_dual` combines
this with `EndoscopicDatum.dual_le` to conclude $H'=H$. In the torus
case the trivial twist turns `D.datum.s_mem` into $s\in H$, and
`TorusDual` gives the required commutation directly. This case uses
neither ellipticity nor a Weil model.
