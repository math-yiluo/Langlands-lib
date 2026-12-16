# Replacing finitely many factors in an orbital integral

`Langlands.TraceFormula.KPFinitePlaceOrbitalStatement` generalizes the argument of
`threePlaceTensor_orbitalIntegral_ne_zero` to any finite set $S$ of finite places.
`kpFinitePlaceOrbital` proves it. This internal result uses the same norm-one
subgroup and split central torus data as `normOneFinitePlaceOrbital_one`, including
injectivity and finite index of character restriction, and right invariance of Haar
measure on the norm-one subgroup.

Fix an element $δ$ of that subgroup with commutative centralizer, the identity
twist and compatible global measures as in the declaration. Write

$$F(t,w)(g)=\left(\prod_{v\in S}t_v(g_v)\right)w(g)$$

for `finitePlaceTensor`, where $w$ is invariant under right insertion at each place
in $S$. Suppose the orbital integral at $δ$ of the positive-torus average of
$F(b,w)$ is nonzero. Suppose also that the orbital integral of $t_v$ at $δ_v$ is
nonzero for some compatible local measures for every $v\in S$. Then the orbital
integral of the positive-torus average of $F(t,w)$ at $δ$ is nonzero.

## Proof

Induct on $S$. For an inserted place $v$, absorb $b_v$ into $w$ and apply induction
to all remaining places. The function $W$ obtained by multiplying the original
$w$ by the new factors at those places is invariant at $v$. Transport the resulting
nonvanishing for $b_v W$ to the measures of `normOneFinitePlaceOrbital_one` by
`twistedOrbitalIntegral_ne_zero_iff_of_isCompatible`. Factoring at $v$ gives a local
orbital integral times a scalar depending on $W$. The product is nonzero, so the
scalar is nonzero. Multiplying by the nonzero orbital integral of $t_v$ proves
nonvanishing for $t_v W$. Transport back to the original measures. The empty set
has identical initial and final tensors.

For the general linear group, `GlobalizationTensor.fullTest_eq_finitePlaceTensor`
writes the full tensor of `GlobalizationFiniteTest` in this form. Its exterior
`fullTestOutside` consists of the infinite factor times the integral characteristic
function away from $S$. Insertion at any place in $S$ leaves both components
unchanged, as proved in `fullTestOutside_mul_finitePlacePointInclusion`.
