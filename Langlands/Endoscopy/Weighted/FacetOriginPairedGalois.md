# Galois transport in two shifted reduction fibres

This module derives a criterion for stability of a translated reduction
fibre. It uses the corrected Galois action on integral sections from
`FacetOriginGaloisLifts` and the common split chart of `FacetGeometricPieces`.
It applies to arbitrary translations satisfying the stated comparison
of coboundaries.

## A common action on the special fibre

Fix a tame operator $\tau$. `SplitChart.Realizes.exists_semilinear`
composes its residue automorphism with the inner and pinned factors
supplied by the split realization. Rationality of the split chart lets
the residue automorphism pass through expansion of Lie coordinates.
Naturality of the adjoint action then gives the intertwining formula on
Lie vectors. On torus points, evaluating characters after the residue
automorphism gives the corresponding formula for weights.

For each of the two origin models, the adjoint comparison in
`FacetOriginTameCoords` and the torus lifts in `FacetOriginGaloisLifts`
now give the two hypotheses of `reduce_of_isGaloisImage`. Both corrected
actions therefore reduce to the same homomorphism on the special fibre.
`Chart.OriginModel.reduce_eq_of_galois` concludes that equally reducing
sections still reduce equally after the two actions.

## Translations

Let $H$ be the image in the group of the first torus shift. A point $x$
in the fibre above $z$ gives a section $s$ with generic point
$HxH^{-1}$ and reduction $z$. Its corrected image $y$ has generic point
$H\sigma(x)H^{-1}$, since the correction $H\sigma(H)^{-1}$ cancels the
action on $H$. This is `OriginFibre.shifted_generic`.

Suppose $ax$ is fixed by Galois. For a Galois element $\sigma'$ on the
second side, choose a tame operator it realizes and a realization
$\sigma$ on the first side. Then $d=sy^{-1}$ has generic point
$$
H x\sigma(x)^{-1}H^{-1}=H a^{-1}\sigma(a)H^{-1}.
$$
Assume a section $d'$ with the corresponding generic point on the second
side and the same reduction exists. Take any $x'$ above $z$ there, and
let $s',y'$ be its section and corrected image. The common action gives
equal reductions of $y$ and $y'$. Thus $d'y'$ reduces to $z$, and its
generic point is the shift of $a'^{-1}\sigma'(a'x')$. Multiplication
by $a'$ puts $\sigma'(a'x')$ in the translated fibre as required by
`OriginFibre.translated_stable`. This argument gives stability. Finding
a fixed point of the second translated fibre is a separate lifting problem.
