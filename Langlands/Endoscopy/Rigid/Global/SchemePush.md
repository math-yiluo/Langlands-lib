# Change of coefficients for a coherent family of cocycles

In Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §4.3 (pp. 64–65), the cocycle $z_v$ is obtained from $z_{\mathrm{sc},v}$ by the map of pairs induced by $G^*_{\mathrm{sc}}\to G^*$. `SchemeRigidLift.pushedAtPlace` performs this operation for any commutative square of group schemes carrying the specified subgroups into one another.

The square sends each geometric point in the image of the first subgroup into the image of the second by composition. Base change preserves the square. `schemePush` and `localSchemePush` apply the corresponding equivariant point homomorphisms. `localize_schemePush` proves equality of cocycles by evaluating at each element of the local extension and using `localizePoint_target`. On cohomology the corresponding identity is [`schemeLocalization_map`](Commutative.md).

For a prescribed global lift, `pushedAtPlace_apply` computes the local value by first applying the global map and then extending coefficients. Consequently, under local band vanishing, the pushforwards for two localizing maps agree modulo coboundaries in the target subgroup. The proof applies the central coboundary comparison to the single pushed global cocycle.
