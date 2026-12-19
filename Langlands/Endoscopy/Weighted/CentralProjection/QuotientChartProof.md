# Cancellation on a quotient orbit

`quotientChart` proves `QuotientChartStatement`. The description of the
stabilizer proves that $i:Sh\mapsto Ta j(h)$ is injective, and continuity
follows by passing to the quotient. It intertwines right translation by $h$
with that by $j(h)$.

Put $C=q_S(V)$. This is compact, and its image is $q_T(aK)$ since the
factor $U$ in $K=Uj(V)$ satisfies $aUa^{-1}\subset T$ and contains $1$.
This image is open by openness of the quotient map. Translating $C$ on
the right gives compact sets with open images covering the domain. For
an open set $D$ and such a compact set $B$, the image of $D\cap B$ is
$i(B)\setminus i(B\setminus D)$ by injectivity. It is open because the
subtracted set is compact in a Hausdorff space. Thus $i$ is an open embedding.

Pull back the ambient quotient measure along $i$. The resulting regular
measure is right invariant by equivariance. The formula
`QuotientIntegration.compactOpenOrbitMeasure`, evaluated on the whole space
after restriction to the indicated orbit, gives its mass on $C$ as
$$
 \frac{dg(K)}{dt(T\cap aKa^{-1})}
 =\frac{dh(V)}{ds(S\cap V)}.
$$
The equality cancels the common positive finite factor in `LocalProduct`.
The second ratio is the mass of $C$ for the given compatible measure on
$S\backslash H$, again by the compact open orbit formula. These masses are
positive and finite, so the scalar supplied by
`QuotientIntegration.exists_pos_smul_eq_of_rightInvariant_quotient` is one.
Pushing the pullback forward gives the required restriction to the image.

The argument uses the group volumes supplied by `LocalProduct`. In
particular it works even when the covering has a kernel. No degree of the
covering enters the quotient mass independently of those volumes.
