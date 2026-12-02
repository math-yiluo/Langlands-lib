# Betti cohomology and arithmetic group cohomology of the Harris CM level

`cmHarrisUnitaryCoefficientRep` restricts `cmHarrisRealCoefficientRep` to
the norm-one real group. `cmHarrisComponentCoefficient` further restricts it
to the actual lattice \(\Delta(t,g)\) of the component. The Lean coefficient
identities use the real chart comparison, functoriality of the algebraic
representation, and the formula for the real component map. A rational point
acts on a pure tensor by \(z\otimes w\mapsto z\otimes\rho(\gamma)w\).
Multiplication by \(\rho_{\mathbb R}(t^{-1})\) transports this action to
the one through \(t^{-1}\gamma_\infty t\).

`CMHarrisBettiGroupCohomologyStatement` asks for a complex linear equivalence
from the scalar extension of the Betti cohomology defined by
`cmHarrisLocalSystem` to the product over the supplied component charts of
Mathlib's `groupCohomology` with these restricted representations. On a
component, the pullback of a local section \(f\) corresponds to the
\(\Delta(t,g)\)-equivariant locally constant section
\(y\mapsto\rho_{\mathbb R}(t^{-1})f(t y,g)\). The domain is a contractible
cover with deck group \(\Delta(t,g)\), so the local system computes group
cohomology. Scalar extension commutes with the cohomology of a finite
cellular complex with this local system, and the finite disjoint union gives
the product. The Lean nonvanishing implication uses faithful flatness of
\(\mathbb C/K\) and pointwise equality in the product.

The local system and its complex coefficients are the ones in Kottwitz,
*On the \(\lambda\)-adic representations associated to some simple Shimura
varieties*, §1, printed p. 655. Harris–Taylor, *The Geometry and Cohomology
of Some Simple Shimura Varieties*, §III.1, printed p. 92, provides the
complex double quotient. Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, 2nd ed., Chapter VII,
§2, printed pp. 139–141, uses the cohomology of the locally symmetric
space with its finite-dimensional coefficient system and its group
cohomology description. The comparison here uses arbitrary algebraic
coefficients as in `cmHarrisLocalSystem`.
