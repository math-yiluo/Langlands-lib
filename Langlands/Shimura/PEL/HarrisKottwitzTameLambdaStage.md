# The uniformizer stage of the tame Harris coefficients

Write \(\ell\) for the rational coefficient prime, \(\lambda\) for the
selected place, \(O_\lambda\) for its integer ring, and \(\Lambda_\lambda\)
for the component lattice at a tame level with the hyperspecial factor
inserted. Let \(\pi\) be irreducible in \(O_\lambda\), so that
\((\pi)=\mathfrak m_\lambda\).

`cmHarrisTameLambdaRationalStageIso` identifies the scalar extension of the
full stage modulo \(\ell^k\) along evaluation at \(\lambda\) with
\(\Lambda_\lambda/\ell^k\Lambda_\lambda\).
`cmHarrisTameLambdaUniformizerStageIso` identifies the cokernel of \(\pi^k\)
on this projected stage with \(\Lambda_\lambda/\mathfrak m_\lambda^k
\Lambda_\lambda\). The formula
`cmHarrisTameLambdaUniformizerStageIso_hom_projection` sends the cokernel
class of \(1\otimes[x]\) to the reduction of the component \(x_\lambda\).

The first isomorphism combines `harrisTorsionEquiv` with
`extendScalarsProductModuleIso`. For the second, \(\ell\) belongs to
\(\mathfrak m_\lambda\) by `harrisCoefficientPrime_not_isUnit`.
The resulting quotient map from \(\Lambda_\lambda/\ell^k\Lambda_\lambda\)
onto \(\Lambda_\lambda/\mathfrak m_\lambda^k\Lambda_\lambda\) has kernel
equal to the image of multiplication by \(\pi^k\). The proof checks this on
lattice representatives and applies `ModuleCat.isColimitCokernelCofork`.
The cokernel isomorphism commutes with the quotient projections, giving the
formula on tensors.
