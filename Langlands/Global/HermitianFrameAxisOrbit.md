# Separating the deep summand of a congruence orbit

For either `FrameAxis` let $v_0$ be its distinguished vector, $C$ the
weighted congruence subgroup for $I$ and $O=Cv_0$ its orbit. Inversion in
$C$ gives the same image. `complementOrbit` records $(1-e)O$ for the
scalar idempotent $e$ in `IsFrameFiltrationAt`.

In a Hausdorff topological ring `IsFrameFiltrationAt.mem_orbit_iff` gives
three necessary and sufficient conditions for $v\in O$.

* The displacement $v-v_0$ belongs to the weighted lattice for $I$.
* The norm of $v$ equals the norm of $v_0$.
* The projection $(1-e)v$ belongs to $(1-e)O$.

The forward implication uses the column tests and preservation of the
pairing. For the converse choose $g\in C$ with $(1-e)gv_0=(1-e)v$.
The difference $v-gv_0$ belongs to the weighted lattice and is fixed by
$e$. Its image by $g^{-1}$ has both properties by `IsFrameCongruenceLevel.mapsTo`
and scalar linearity. Thus $g^{-1}v-v_0$ lies in the weighted lattice for
$J_0=eI$. The norm equality now permits `IsDeepFrameFiltration.lift_first`
or `lift_middle` to give $k$ in the smaller congruence subgroup taking
$v_0$ to $g^{-1}v$. The product $gk$ gives the requested orbit membership.

`displaced_mem_orbit_iff` combines this criterion with
`FrameAxis.norm_corrected`. It tests membership in the original cube,
vanishing of the corrected deviation and membership of the complementary
projection in the complementary orbit. The coordinate correction leaves
that projection unchanged.
