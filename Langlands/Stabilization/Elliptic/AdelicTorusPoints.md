# Conjugate projections on torus points

Let $E/F$ be a finite Galois extension of number fields as in
`AdelicTorusScalars` and let $T$ split over $E$. This module transfers
`AdelicTorusTensor` to actual points of $T$. The commutative group `AP`
is $T(E\otimes_F\mathbb A_F)$, and `LP` at $p$ is the group of local
points over $\Omega_p$ of `AdelicTorusLocalization`. Write $P_p(g)$ for
`proj`, induced by `atPlace` on the coefficient algebra.

The cocharacter lattice $D$ over $E$ admits integral coordinates (`coords`)
by choosing a splitting isomorphism. `eval_map` shows that cocharacter
evaluation intertwines a semilinear coefficient map with the tensor of its
unit map and the action of the corresponding element of $G$. The proof
uses `TwistedElliptic.Coordinates.evalEquiv` and extends
`TwistedElliptic.Coordinates.cocharacterValue_semilinear_of_eq` from pure tensors by addition.
Using $j_p$ for the local algebra structure yields compatibility with
conjugate projections (`eval_at`) and with local Galois action (`eval_act`).
Directly on the coefficient algebras one gets
$$P_p(g)(h x)=P_p(gh)x,\qquad
  \tau(P_p(g)x)=P_p(d_p(\tau)g)x$$
by checking pure tensors and using functoriality of points.

At finite places `integral` is the image of the tensor of valuation units
with $D$ under `intEval`, which is injective by `tInc_injective` and the
evaluation isomorphism. For fixed $x,g$, `eventually_proj` shows that
$P_p(g)x$ is integral at almost all finite places. `proj_ext` shows that
all $P_p(g)$ together detect equality. Finally `proj_glue` constructs an
actual point from values $f_p(g)$ satisfying
$\tau f_p(g)=f_p(d_p(\tau)g)$ and integral almost everywhere simultaneously
for all $g$. Apply inverse local evaluation, use `tAt_glue` on the resulting
tensors, and evaluate the resulting global tensor. The evaluation formulas
verify the hypotheses and the recovery of each prescribed point.
