# The affine Springer fibre away from the discriminant

`SpringerGoodReductionStatement` concerns a split pinned group over a field
$k$ in `GoodCharacteristic`, a coefficient field extension $K/k$, and a
`SpringerComparison` for the adjoint action, characteristic map and Kostant
section. Suppose the root discriminant of the parameter $a$ is a unit in
$K[[t]]$. Then the entire disc maps into the regular semisimple base. In
particular the parameter is generically regular.

On every commutative $K$-algebra the inclusion of the regular locus in the
affine Springer fibre is bijective. The resulting description of the full
fibre by the local Picard functor is natural and intertwines multiplication
with the Picard action. The complement has dimension $\bot$ in the sense of
`complementDimension`.

If $K$ is algebraically closed, the cameral algebra is finite as a module
over $K[[t]]$, and the Lie defect dimension is zero. The full fibre admits
an ind-scheme presentation with every stage of finite type
(`IndSchemePresentation.FiniteType`). Every presentation has dimension zero,
strictly larger than the dimension of the nonregular complement.

This is a consequence of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §§1.1 and 1.4 (pp. 8, 12–13), §3.2 (p. 40), Proposition 3.3.1
(p. 42), and the dimension results of §3.7 (pp. 46–47). The invariant of a
framed section stays in the regular semisimple base, so the regular orbit
description applies everywhere. The conductor formula forces the defect to
vanish. This gives the strict inequality of Proposition 3.7.1 for these
parameters using the field hypotheses of the split comparison results.
The unit hypothesis restricts the result to this case of good reduction.
