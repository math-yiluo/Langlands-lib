# The irreducible distinguished multiplicity constituent

`harrisDistinguishedModuleProjection` constructs the required constituent
from a finite irreducible type of the subgroup `H` of `K_∞` whose
distinguished matrix is scalar. The type occurs in the finite orbit
span of a nonzero vector. The evaluation isomorphism of `HarrisDistinguishedMultiplicity`
identifies the Harris module with the tensor product of its multiplicity
space and that type. Evaluation at a fixed nonzero vector in the type
embeds the multiplicity space into the restriction to the distinguished
pair. This embedding transfers the tangent, covariance and finiteness
conditions and pulls back the invariant positive form.

For admissibility, tensor each distinguished intertwiner from a finite
continuous source with the identity on the commuting type and apply
evaluation. This embeds the space of distinguished intertwiners into the
intertwiner space for `K_d × H`. Multiplication `K_d × H → K_∞` is a
topological quotient. The quotient of the finite tensor source by the
intersection of the kernels of the product intertwiners carries a
continuous finite-dimensional representation of `K_∞`. Each intertwiner
factors through this source, so Harris admissibility gives finite
dimension. A basis coordinate in the commuting type detects the
inverse image of the given vector under evaluation and intertwines the
distinguished compact and Lie actions.

Kottwitz (1992), pp. 654–655, gives the centralizer `K_∞` and the real
unitary product. For the distinguished compact group, admissibility
uses the finite-multiplicity convention of Getz–Hahn (2024), Definition
4.4.4. On `K_∞` the hypothesis `IsAdmissibleGKModule` gives
finite-dimensional spaces of intertwiners from continuous
finite-dimensional representations.
