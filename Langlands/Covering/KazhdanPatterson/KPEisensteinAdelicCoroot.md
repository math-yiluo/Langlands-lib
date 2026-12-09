# Canonical coroot lifts for the adelic Kazhdan–Patterson series

For an adelic matrix, the \(n\)-th powers of its lifts agree because two
lifts differ by a central coefficient killed by \(n\). In the topology
of the cover the power map on lifts factors continuously through the
surjective open projection. Applying this map to a transvection with
parameter divided by \(n\) gives the canonical root lift. Rational root
lifts agree with the rational splitting because it is a homomorphism.

The signed Weyl root word is the product of three lifted transvections.
The agreement on rational transvections identifies the word at a principal
idele with the rational splitting of the signed Weyl matrix in
`kpAdelicWeylRootLift_rational`.
The coroot lift multiplies the root word at an idele by the word at
\(-1\). Applying `toGL_rootWeylMatrix_mul_negOne` at every completion
gives its diagonal projection, with entries \(a\) and \(a^{-1}\) in the
two root positions and \(1\) elsewhere. At a principal idele the rational
splitting takes the rational coroot matrix to the adelic coroot lift.
The lift is continuous since each factor is a continuous root lift
evaluated at the idele or its inverse.

The function `kpAdelicPowerCoroot` evaluates the lift at \(a^n\).
All its diagonal coordinates are \(n\)-th powers, so its values lie in
`kpPowerCenterPreimage`, and it is continuous in the subgroup topology.

These constructions use the power-lift characterization of the
unipotent splitting and the usual Steinberg root words. The coroot
word underlies the root-power characters in Kazhdan and Patterson,
*Metaplectic forms*, §I.2 and §II.1.
[Kazhdan and Patterson, *Metaplectic forms*](https://www.numdam.org/articles/10.1007/BF02698770/)
