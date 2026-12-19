# The normalized lift of a regular Cartan point

`Langlands.Endoscopy.Weighted.kostantBigCell` proves
`KostantBigCellStatement` over the given field in `Ngo.GoodCharacteristic`.
Write $H$ for the regular toral vector, $e$ for the pinned raising vector,
and $f$ for the principal lowering vector. The proof combines the regular
toral orbit and slice constructions of Kottwitz §§2.4 and 4.2–4.3 in the
grading conventions of Ngô §§1.1–1.2. The source locations and sign
conventions are given in [KostantBigCell](KostantBigCell.md).

The two conjugations are constructed in
[KostantElimination](KostantElimination.md) using the action estimates
of [KostantRootAction](KostantRootAction.md). The first eliminates the
negative degrees of the difference from $H+f$ using the nonzero root
values at $H$. The second eliminates the nonnegative degrees modulo
$\ker(\operatorname{ad}e)$ using the principal grading. Thus there are
$v\in U^-(k)$ and $u\in U^+(k)$ with
$$
 \operatorname{Ad}(v)H=H+f,\qquad
 \operatorname{Ad}(u)(H+f)\in f+\ker(\operatorname{ad}e).
$$
Both constructions use finite sums and products over $k$.

The theorem `kostantBigCell_of_lifts` in
[KostantLiftUnique](KostantLiftUnique.md) identifies this last point
with the prescribed value $Y$ by invariance of its characteristic and
the section property on the slice. It also proves that $uv$ is the
unique transporter in $U^+(k)U^-(k)$. The quotient of two transporters
centralizes $H$, so it lies in the torus. Triviality of each unipotent
subgroup's intersection with the opposite parabolic forces the quotient
to be the identity. This applies to all normalized factorizations,
independently of the intermediate point.
