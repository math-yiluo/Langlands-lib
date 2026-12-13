# Haar measures in a compact factorization

Let \(E=PK\) with \(P\) closed and \(K\) compact open in a second countable locally compact Hausdorff group. `CoverInduced.normalized_factorization` chooses left Haar measures \(\mu,\nu,\kappa\) giving mass one to \(K\) in \(E\), to \(P\cap K\) in \(P\), and to \(K\) itself, respectively. All three normalizing sets are compact with nonempty interior. The Borel structures used on subgroups agree with those induced by the ambient Borel structure.

`CompactFactorization.exists_pos_eq_smul_map_mul_prod` gives proportionality of \(\mu\) to the image of \(\nu\times\kappa\) by multiplication. The inverse image of \(K\) is \((P\cap K)\times K\), so the constant of proportionality is one.

`lift_factorization` pulls a factorization back along a surjective homomorphism. If \(q(x)=pk\), choose \(y\) over \(k\) and write \(x=(xy^{-1})y\). `haar_subProj` shows that a proper surjection takes Haar measure on the inverse image of a closed subgroup to Haar measure there. Properness of the restriction follows by composing with the closed subgroup inclusion and applying `isProperMap_of_comp_of_t2`. This supplies the cocompact filter condition in `isHaarMeasure_map`.
