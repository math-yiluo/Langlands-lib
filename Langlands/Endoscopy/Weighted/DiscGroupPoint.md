# Generic group points under a change of disc

Let $M$ be an integral model of a group $G/F$ over a domain $R$ with
fraction field $F$. Take another domain $B$ with fraction field $L$ and
compatible algebra structures along $R\to B\to L$ and $R\to F\to L$.
For $g\in G_L(L)$, `groupPoint_fst` projects the point of the model over
$B$ to the point of $M$ given by the coefficient point of $g$ and the
generic identification of $M$. The calculation uses
`IntegralModel.baseChangeGenericIso_hom_fst` and cancels the comparison
isomorphism against its inverse.

Suppose a `DiscSquare` identifies $A\to E$ with $B\to L$, and $U$ over
$\operatorname{Spec} A$ has a morphism $m$ to the original model over the
resulting map to $\operatorname{Spec} R$. The morphism `modelLift` to the
model over $B$ is the pullback lift of $m$ and the disc projection.
`modelLift_point` proves that an $E$-point of $U$ maps to the model point
of $g$, along the specified identification of punctures, if its composite
with $m$ is the corresponding coefficient point in $M$. The first
pullback projection gives precisely the hypothesis by `groupPoint_fst`.
The second projection is fixed by the base.

The last calculation, `genericPoints_model`, concerns another model chart,
a group $H$ over a ring $S$ with a specified isomorphism $G\simeq H_F$,
and a map from its underlying scheme to $M$ commuting with the maps from
$G$. For an $F$-algebra isomorphism $e:L\simeq K$ with scalar tower
$S\to F\to K$, the image of the transported point in this chart projects
to the coefficient point in $M$ precomposed with $\operatorname{Spec}(e)$.
This follows by `genericPoints_left`, `rationalTransport_coeff` and the
assumed generic square. It supplies the projection calculation for the
Laurent series chart.
