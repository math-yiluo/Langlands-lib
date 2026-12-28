# Scaling the orbital measure of a product

The global Levi products in Arthur, *A stable trace formula III*, §3,
pp. 39–41, require comparison of product measures with a basis
normalization. This module treats the measure calculation at one
fixed lift on the central height domain.

Let \(m,n\) be nonzero regular right invariant measures on the same
centralizer quotient. `MassRatio` asks for one set \(U\) with
\(0<n(U)<\infty\) and \(m(U)=t\,n(U)\). Proportionality of orbital
measures supplies a positive scalar, and cancellation of \(n(U)\)
identifies it with \(t\). `scaleUnit` embeds the positive scale of
one quotient measure relative to another into the complex units.

For two families \(m_i,n_i\) of local quotient measures,
`productMeasure_scale` proves that the product of the \(m_i\) is
the product of the \(n_i\) multiplied by the product of the local
scales. The proof compares finite product measures on measurable
rectangles and pushes the equality through the inverse of the
centralizer quotient homeomorphism.

Suppose an orbital measure \(\rho\) gives \(a\) times the basis
evaluation. Suppose the product of the \(n_i\) has mass ratio \(b\)
relative to \(\rho\) on one such set, with \(b\ne 0\). Then
`DistributionBasis.OrbitalRatio.product` gives the normalization
of the product of the \(m_i\) as
\[
 \left(\prod_i \operatorname{scaleUnit}(m_i,n_i)\right)b\,a .
\]
The two measure equalities give integrability by positive rescaling
and the displayed factor by linearity in the measure. Central
translations of the lift are outside this fixed-lift calculation.
