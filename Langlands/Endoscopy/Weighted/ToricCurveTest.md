# The toric test over a regular open of a curve

For an integral scheme $Y$, `curveGeometricPoint` is the composite
$$
 \operatorname{Spec}\overline{\kappa(\eta)} \longrightarrow
 \operatorname{Spec}\kappa(\eta) \longrightarrow Y
$$
for the generic point $\eta$. Its image contains $\eta$, so it is dominant,
and schematic dominance follows since $Y$ is reduced. The source is
Noetherian, so the map is quasi-compact.

If $Y$ is smooth of relative dimension one over a field $K$ algebraic
over $k$, `curveGeometricPoint_trdeg` gives a $k$-algebra structure on
$\overline{\kappa(\eta)}$ of transcendence degree at most one. Indeed the
generic residue field has transcendence degree at most one over $K$ by
`IsolatedFibrePoint.residueFieldTrdeg_genericPoint_le`. Additivity of
transcendence degree gives the same bound after extending the generic
field algebraically and restricting scalars to $k$.

## Application to marked Higgs objects

Let the family $F$ be smooth of relative dimension one over $K$ as above.
Suppose $R\to F$ is an open immersion with $R$ integral and the parameter
$a$ maps $R$ to an open $D$ of the characteristic space. Take a
`RegularTorusChart` for $J$ on $D$, with finite free character lattice,
surjective toral cover over $D$ and surjective outer cover. Applying
`RegularTorusChart.isTorusAt` to the image of the geometric generic point
of $R$ in $D$ and comparing successive base changes gives a torus for
$J_a$ at that point. The dimension argument applies to $R$ since the
open immersion has relative dimension zero. This proves
`hasToricCurvePoint_of_chart`.

Now suppose $k$ is finite, $F$ is integral and proper over $K$, and a
nonempty marking $W\to F$ factors through the open immersion $R\to F$.
Assume $J$ is smooth affine and commutative, $G$ is smooth affine with
geometrically connected fibres, and stabilizer evaluation identifies $J$
with the stabilizer on an open containing $\chi^{-1}(D)$. Then the
groupoid of Higgs objects with frames of a prescribed lifted field on $W$
has at most one arrow between any two objects (`fieldFrames_thin_of_chart`).
Indeed the mark makes $R$ nonempty, hence integral and connected, and
its inclusion is schematically dominant. Properness makes $F$ Noetherian,
so the open immersion is quasi-compact. The preceding toric test gives
the remaining input of `fieldFrames_thin`.
