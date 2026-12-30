# Unramified places of products of induced tori

`Langlands.Endoscopy.Global.InducedTorusProductUnramifiedStatement` concerns
two induced tori $T,U$ over a number field $F$ and a finite place $v$.
Suppose `IsUnramifiedGroup v` holds for the base changes of both tori to
$F_v$. Then it also holds for the base change of their product
`CommGroupScheme.prod T U`. This is the product used for the kernel of
[`AuxiliaryFibreProduct.fibre`](AuxiliaryFibreProduct.md).

This is a consequence of the geometric definition of unramifiedness.
A torus is its own geometric Borel, so it is quasi-split. Moreover,
`IsMaximalTorus.isIso_of_torus` identifies each maximal torus with
the ambient torus. Thus the remaining condition is splitting over the
inertia fixed field of $F_v$. Base change preserves the product by
`baseChangeTensorIso`, and `IsSplitTorus.tensor` gives splitting of the
product. The hypotheses require unramifiedness of each factor at the
specified place independently of inducedness.
