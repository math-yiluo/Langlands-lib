# Removing the shift of a cap coefficient

This is a derived calculation for the perverse cap morphisms in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §7.4.7 and Proposition
7.7.4. Its inputs are morphisms of bounded constructible complexes on one
base. The perverse objects $K,L$ can be any two objects of the heart.

For shifts $v-1=u$, `capColumnMap` converts a morphism
$K[u]\to L[v][-1]$ to a morphism $K\to L$ in the heart. Compose with
the inverse of shift addition, then take the preimage under the fully
faithful shift by $u$. `capColumnMap_shift` recovers that composite.

`capColumnShift` uses the shift sequence of ordinary cohomology followed
by the geometric fibre. The comparison for $-1$ agrees with
`capStalkShift`. The composition rule for the shift sequence then gives
`capColumnShift_comp`. With naturality this proves `capColumnMap_stalk`
in any total degree $m$ and ordinary degree $l=v+(m-1)=u+m$.

`capMatrixEntry` first inserts $K[u]$ into the ambient complex, applies a
degree minus one map, and projects to $L[v][-1]$. By naturality of the
cap shift the projection can be evaluated after the cap shift in degree
$m-1$. This gives `capMatrixEntry_stalk` at every point for a single
morphism of the heart. In particular the construction itself requires
no choice of stalk.
