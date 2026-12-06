# Product orbital integrals of the Harris Hecke test

Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §§4–5, uses the real and finite factors
of each adelic orbital integral and, at the selected prime, splits the finite
factor again. The product measures here are transports along the centralizer
quotient homeomorphisms induced by the two group splittings. Both identities
use total Bochner integrals with \(s\)-finite factor quotient measures.

`splitFiniteOrbitalMeasure` transports measures on the ordinary centralizer
quotients at \(p\) and away from \(p\).
`orbitalIntegral_heckeConvolution_splitLocalTest` assumes that `localSplit`
sends the compact open level \(J\) to \(L_p \times K^p\), that the support
of the Hecke element projects into \(L_p\), and that the local group at \(p\)
is second countable. The proof uses the finite test factorization and
`twistedOrbitalIntegral_product` with identity twists. The factors are the
orbital integral of the complex-valued spherical test and that of the Hecke
function restricted along \(x^p \mapsto (1,x^p)\), with coefficients sent
to \(\mathbb C\).

`realFiniteOrbitalMeasure` transports the real and finite measures to the
quotient by the centralizer of the image of the rational representative.
`orbitalIntegral_orbitTest` applies the same product integral lemma with the
norm-one real group assumed second countable. The real integrand restores
the positive real scale of the rational point to the norm-one component
before evaluating the real test.
