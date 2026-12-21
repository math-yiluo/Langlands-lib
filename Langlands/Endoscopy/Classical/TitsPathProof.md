# Pinned products in a faithful frame

`Langlands.Endoscopy.ClassicalTits.Frame.path` proves the `Path` assertion
of [TitsApplication](TitsApplication.md) for a triple of standard Levis
in any of the classical frames over a splitting field of characteristic
zero. It uses `Realizes` for the source, `Standard` for the middle and
final levels, and `Transport` and `WeylRange` for each of the three ordered
pairs. The argument allows a disconnected group.

## One representative for both transport conditions

Write $N(a)$ for the prescribed matrix of an allowed relative action $a$.
`Frame.exists_pinned` takes $g$ from `Transport`, which specifies the
component of $g$ and characterizes when $g$ transports the full Levis.
The existence clause of `WeylRange` gives another representative $j$
transporting the connected Levi and its upper triangular and diagonal
pair. Both read as $N(a)$, so faithfulness gives $j=g$.

Relativity includes validity. Hence [pinnedMatrix](TitsPinningProof.md)
gives a reduced word for the connected part of $a$ and identifies $N(a)$
with the product for every such word followed by the component factor.
For every cocharacter $y$ and unit $t$ over the splitting field,
[matrix_mul_torus](TitsCompatibilityProof.md) gives
$N(a)T_y(t)=T_{ay}(t)N(a)$. These are the remaining assertions of `Pinned`.

## The correction in the source Levi

Apply this construction to $a,b$ and $ba$ to get $g,f,j$, respectively.
`Frame.Allows.comp` and `Levi.Relative.comp` give the hypotheses for the
composite. The source realization supplies faithfulness for all three
pairs because they share the frame.

By [productLaw](TitsProductProof.md), there is an integral cocharacter $x$
in the source split central lattice with $x=\operatorname{defect}(k,a,b)$.
[Coroot.defect_eq_sum_counterpart](TitsCompatibilityProof.md) rewrites
this as the sum over returning positive absolute roots,

$$
x=\sum_{\alpha>0,\ a\alpha<0,\ ba\alpha>0}\alpha^\vee.
$$

Use the rational homomorphism $c$ chosen by `Frame.eval` for this $x$.
`Frame.represents_eval` identifies its matrices and centrality properties.
The product law gives

$$
fg=j\,c(-1),\qquad c(-1)\in Z(M_D),\qquad c(-1)^2=1,
$$

where $M_D$ is the entire source Levi. This is the source convention
of the product formula described in [TitsApplication](TitsApplication.md).

## Transport of the full Levis

If both actions are fully relative, `Levi.FullRelative.comp` gives the
same condition for the composite. The three full transport equivalences
in `Pinned` then let us use exactly $g,f,j$ as `Lift` representatives.
Set $z=c(-1)^{-1}$ in $M_D$. The center is a subgroup, so $z$ is central.
Right multiplication by $z$ gives $j=fgz$, the defining equation of
`GenericIntertwining.LiftProduct`. Double inversion gives $z^{-1}=c(-1)$,
and $z^2=(c(-1)^2)^{-1}=1$.
