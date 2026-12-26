# The ordinary parameter is well defined

`OrdinaryParameterStatement` makes explicit the independence of the endoscopic lift underlying the local character in Ngô, Remark 1.9.3 and §1.11. It concerns the local torus at the generic parameter in an `OrdinaryPair`.

There is exactly one Galois-fixed dual point satisfying `OrdinaryPair.IsParameter`. Each endoscopic lift has an ambient lattice chart after transfer. In every such chart the same fixed point evaluates at the cocharacter corresponding to $\nu$ as $\kappa(\nu)$. Thus the coordinates used in the definition, initially specified in some chart, hold in all transferred charts.

There is exactly one character of the torus cohomology group satisfying `OrdinaryPair.HasCharacter`. The separable closure of the ambient orbit admits an isomorphism to the canonical separable closure. For every such isomorphism the set of completed parameters of `OrdinaryPair.IsCompletedParameter` is nonempty. This last assertion gives existence only. The comparison of orbital integrals is a further problem.
