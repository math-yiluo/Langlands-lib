# Elliptic triples at the Frobenius extension of the local test function

`frobeniusEllipticClasses` specializes the quotient of elliptic triples
to `KottwitzLocal.TestDatum`. The extension, arithmetic Frobenius and
embedding in `ℚ̄_p` are those of the hyperspecial test function.
The product length is the degree of the extension over `ℚ_p`, given
by `localDegree p θ nfun * j` for the `j`th geometric Frobenius power.

`norm_eq_testDatum_norm` compares the two definitions of the ordered
norm. One raises the scalar automorphism to each exponent and extends
it to points. The other iterates the action on the points. The
induction uses functoriality of `AlgebraInvolution.pointsMap`, so all
factors agree in order and the products agree.

R. E. Kottwitz, *Shimura Varieties and λ-adic Representations* (1990),
§2, pp. 164–165, uses this unramified extension and ordered norm for the
local entry of the triple.
`kottwitz-1990-shimura-varieties-lambda-adic-representations`,
SHA-256 `f64cd2fe4e3e71b844e9787e12cef417d7df2b3417369fbe2c2ce8a50cc262e7`.
The same norm is used for the norm fibre
in *On the λ-adic representations associated to some simple Shimura
varieties* (1992), pp. 662–663, in the passage from (5.1) to (5.2).
`kottwitz-1992-lambda-adic-simple-shimura`,
SHA-256 `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
