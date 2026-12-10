# Finite adelic similitude Haar products

Fix a full order \(\Lambda\) in a finite-dimensional rational algebra with
involution. For each finite place \(v\), let \(K_v\) be the level-one
completed-order subgroup and \(g_v\) a Haar measure on the local similitude
group. Suppose the product of the masses \(a_v g_v(K_v)\), with supplied
nonnegative factors \(a_v\), converges to a positive number \(b\). For any
positive normalization constant \(r\),
`exists_isCongruenceTamagawaFiniteProduct_of_hasProd_base` constructs a Haar
measure on the finite adelic similitude group satisfying
`IsCongruenceTamagawaFiniteProduct` for these data. The definition
`congruenceTamagawaFiniteProductHaar` selects this measure.

The level-one adelic congruence subgroup is the base cylinder. The proof
scales Haar measure so that this compact open subgroup has mass \(b/r\).
Inserting local similitudes at finitely many places gives the lifting
hypothesis of `Langlands.measure_cylinder_mul_prod`. When a compact open
cylinder differs from the base on a finite set \(S\), that lemma changes
its mass by the product of the ratios \(g_v(U_v)/g_v(K_v)\) over \(S\).
Multiplying the convergent base product by these same finite corrections
gives the cylinder formula, including cylinders of mass zero.
