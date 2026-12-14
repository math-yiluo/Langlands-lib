# Spherical sections at the completions

The product of general linear groups over the places above a rational prime has a level given by integrality of each matrix and its inverse. `completionCosets` identifies the quotient by this level with the product of the local spherical quotients for `CompletionPadic.padicField`. The inverse assembles one representative at each place. The comparison of levels follows from the canonical norm criterion for membership in the adic integer ring. Transporting residue fields across the ring identification gives the residue size used in the linear chart.

`completion_section_eq_weight` evaluates the local spherical section on the indicated component of a coset. Factor a representative into an upper triangular element and a level element. The latter drops out by right invariance. The canonical discrete valuation and the completion valuation have the same order and both are surjective, so the orders on the diagonal are exactly the corresponding component of the linear Iwasawa valuation. The upper triangular section formula now gives the claimed weight.

This is a derived comparison of `UnitaryBaseChangeLinearIwasawa` with `SatakePrincipalSeriesSection`. The coset construction follows the product decomposition in `UnitaryBaseChangeLinearWeyl` using the canonical completions directly.
