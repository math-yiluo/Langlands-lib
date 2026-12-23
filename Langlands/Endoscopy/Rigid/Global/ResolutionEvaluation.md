# Local evaluation on the two tori of the resolution

Kaletha, *Global rigid inner forms*, §3.5, (3.17) and the adelic
comparison on pp. 39–40 use two tori with character lattices $Y_i$ and
$X_i$. To restrict this comparison to $\Gamma_v$, `Points.specialize`
applies `GeometricAdeles.evaluateUnit` at $(v,1)$ to values of characters.
For a lattice $B$ with action $\rho$ the corresponding local action is

$$
 (d\cdot p)(a)=d\bigl(p(\rho(\operatorname{decomp}_v(d)^{-1})a)\bigr).
$$

`Points.specialize_smul` proves equivariance by the decomposition formula
for geometric adeles. `Points.continuous_localAction` treats finite free
lattices on which an open subgroup acts trivially. Intersecting this
subgroup with the open stabilizers of the values at a finite basis gives
an open subgroup fixing the point. This proves continuity for the discrete
topology on points.

Both tori have this continuous action since the preimage of the subgroup
of the level fixes both lattices. `local_isogeny_smul` and
`local_downT_smul` use the equivariant inclusion of the relation lattice
and the equivariant transition on $Y$. `local_embed_smul` uses equivariance
of the presentation $Y_i\to M_i$ and the chosen embedding of closures to
identify the action on the embedded band with the decomposition action
on its global geometric points.
