# Half-density product for an induced row

Let $i$ be an admitted root subsystem on a Levi face of the diagonal
construction. Write $q$ for the residue cardinality at the retained place,
$e$ for the projection degree and $m$ for the section degree. Suppose the
ambient discriminant on the first chart is nonzero and the section represents
the retained parameter. Use a transverse section and the local models of
`DiagonalPlaceFactors`.

For the product $z_i$ of half-densities used by `LocalFactor.nodeFactor`,
`BranchList.node_density` proves

$$
 z_i>0,\qquad z_i^2 q^{m e |i|}=1.
$$

For even $m$, `BranchList.node_normalization` thus gives
$q^{(m/2)e|i|} z_i=1$. The exponent counts every root in the subsystem.

`HasNodeDensity` expresses a local calculation for an induced datum with
root set indexed by $i$. At a place of cardinality $q^d$ where the restricted
root product has valuation $n$, the positive factor has square $q^{-dn}$
when $q>0$. The Lean predicate uses multiplication by $q^{dn}$, avoiding
division. Both the given top models and the chosen models on proper faces
satisfy it by applying `LocalLieFamily.densityAt` to a restricted representative.

On each branch `aeval_common` identifies that root product with the evaluated
induced discriminant. The split auxiliary branch has order zero. On the
exceptional list `ClosedBranch.value_eq` gives the principal ideal orders,
and at the retained point `induced_retained_order` gives the corresponding
order with residue degree one. Multiplication of the `DensityAt` identities
adds the exponents. `inducedTotalOrder` computes this sum and the index
equivalence replaces the number of roots of the model by $|i|$. Finally
positivity selects the square root for even $m$.
