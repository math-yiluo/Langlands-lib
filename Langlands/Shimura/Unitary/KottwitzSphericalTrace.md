# The trace of the spherical test function

`Langlands.Shimura.KottwitzLocal.SphericalTraceIdentity` gives the local
spherical trace used in (5.2) and (5.5) of Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties*, Invent. Math.
108 (1992), §5, pp. 662–663, with the Satake normalization of Kottwitz,
*Shimura varieties and twisted orbital integrals*, Math. Ann. 269 (1984),
Theorem 2.1.3 and (2.2.1), pp. 294–295.

The input is `SphericalBaseChange` for the chart at an unramified prime and
a positive `j`. With `f_j` defined as the base-change image of the cocharacter
double coset, `rationalHeckeCoefficients` applies the coefficient map from `ℚ`
pointwise. `sphericalHeckeAction` is the action of that function on the fixed
vectors of the chart level. This uses the ordinary action with hyperspecial
volume one. Its trace is the test-function trace because the bi-invariant
operator factors through projection onto those fixed vectors. Admissibility
ensures that this space is finite dimensional.

The premise `IsKottwitzFramePolynomial` gives the spherical irreducibility
and the normalized Satake parameter through its principal-series condition.
The polynomial uses the dual pinned representation prescribed by the
inverse-opposite identification of the right frame with the ordinary group.
Its Frobenius includes the weight factor of Theorem 2.1.3 and (2.2.1). The
trace uses the `j`th power of that reflex-place Frobenius, while the extension
in the test-function construction has degree `localDegree p θ nfun * j` over
`ℚ_p`.

For a coefficient field `L` and a frame polynomial `P` over `L`, the statement
identifies the image of the trace in any splitting field of `P` with the sum
of the `j`th powers of the roots of the mapped polynomial, counted with
multiplicity. It gives the same identity after any embedding `L →+* ℂ`.
`sphericalHeckeTrace_baseChange` identifies each image of the trace with the
trace of the scalar-extended endomorphism of the finite-dimensional spherical
component. The identities thus use the same coefficient-field action in the
splitting field and in the complex realization.
