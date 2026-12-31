# Descending the cocycle to a relative Weil group

The lemmas in `InducedCentre` reduce global lifting to a lifting theorem on relative Weil groups. They use the specific right translation and normalized quotient actions of `ZPairInduction`.

`hasLift_iso` pulls the given cocycle back along the inverse topological isomorphism, applies lifting and pulls the lifted cocycle back again. The element of the quotient defining the coboundary is unchanged. For the finite quotient of the absolute Galois group, `finiteLayer` uses the Krull neighborhood basis at the identity. The kernel contains the fixing subgroup of a finite Galois layer $E/F$. Restriction onto $G=\operatorname{Gal}(E/F)$ is surjective and has that fixing subgroup as kernel, giving the required homomorphism $G\to\Gamma$.

Write $p:W\to R$ for the projection to $R=W_{E/F}$ and $q:R\to G$ for the arithmetic projection. Put $U=\ker(qp)$. On $U$ the normalized quotient action is trivial, so a cocycle restricts to a homomorphism. Since the quotient is abelian and Hausdorff, the cocycle is trivial on the closure of $[U,U]$. By `Stabilization.Local.WeilAbelianization.level_surjective` and `Stabilization.Ordinary.Local.weilLevelAbelianization`, $p$ is an open surjection and this closure equals its kernel.

`hasLift_quotient` now factors the cocycle through $p$ using a set-theoretic section. The factor is continuous by the quotient topology and is a cocycle by surjectivity. Composing the lifted cocycle with $p$ proves the original lifting assertion. `hasLift_global` combines these steps, using `WeilMapSystem.restrictNormalHom_toGalois` to identify the given finite action with the one obtained from the layer.
