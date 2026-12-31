# A common tame splitting field for two rational maximal tori

`TameConjugacy.common_splitting` gives an intermediate field contained in the
framed tame field over which two specified rational maximal tori of a chart
group split. It uses the prime and rank bounds, independently of the chart's
transport.

First consider a lattice representation $\rho$ of the absolute Galois group
trivial on the subgroup fixing some finite extension. Its kernel is open. By
`LocalField.galoisFactorOfOpenKernel` the kernel cuts out a finite Galois
extension $E$ of degree equal to the cardinality of the image. On viewing
$\rho$ as a homomorphism into the group of linear automorphisms, the image is
therefore finite. If the lattice has rank at most $p-2$, where $p$ is the
residue characteristic, `not_dvd_card_of_lattice` says $p$ does not divide the
image order.

For each $z\in E$, its inertia stabilizer contains the kernel of the restricted
representation. The orbit cardinality, equal to the index of this stabilizer,
divides the restricted image order and hence the full image order. The criterion
`tameDescent` places $z$ in the framed tame field, so $E$ lies in that field.

Apply this argument to the action on absolute characters. Over the separable
closure the given maximal torus and the chart torus are maximal split tori.
`smoothMaximalSplitTorusConjugacy` gives an isomorphism, and
`characterLattice.congr` together with `C.L.weight` identifies the lattice with
$D.X$. The bound $\operatorname{rank} D.X\le N$ and $N+2\le p$ give the
required inequality. `torusLatticeGaloisContinuity` provides the finite
extension used to show openness. The resulting field $E$ splits the torus by
`isSplitTorus_of_fixingSubgroup`. Finally the compositum of the two fields still
lies in the framed tame field and splits both tori by
`WeilProductRestriction.isSplitTorus_of_le`.
