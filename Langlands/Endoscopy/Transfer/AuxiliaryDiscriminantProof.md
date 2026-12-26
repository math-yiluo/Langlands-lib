# Proof of the auxiliary discriminant comparison

`auxiliaryDiscriminant` establishes `AuxiliaryDiscriminantStatement` in three steps.

## Descent to the endoscopic group

Write $a,b$ for the twisted adjoints upstairs and downstairs. If a surjective
linear map $s$ intertwines $a,b$ and reflects fixed vectors, it induces a
bijection of the quotients by the fixed spaces. In `quotient_det` the map is
constructed by `Submodule.mapQ`. Injectivity is checked on representatives,
and surjectivity follows by lifting a representative. This equivalence
conjugates the induced maps $1-a$ and $1-b$, giving equal determinants.

`AuxiliaryDiscriminant.project` takes $s$ to be the differential of the
auxiliary projection. Smoothness of its torus kernel gives smoothness of the
quotient and hence surjectivity of the differential. Differentiation of
`Auxiliary.adjointAt_hom_comp_π` gives intertwining. If $s(x)$ is fixed,
$(1-a)x$ belongs to the Lie algebra of the kernel. This algebra is fixed by
$a$ by `Auxiliary.i_comp_adjointAt_hom`. Thus $(1-a)^2x=0$. The regular
point is semisimple, and the geometrically inner twist has finite geometric
outer order. `TwistedSemisimple.ker_displacement` now gives $(1-a)x=0$.

## Geometric conjugacy

`polynomial_of_lift` compares characteristic polynomials of $a-1$ for two
operators whose extensions are conjugate. First check the intertwining on
pure tensors and their sums. Transport the conjugacy back to the tensor
product, use `LinearMap.charpoly_baseChange`, and use injectivity of the
coefficient embedding to descend the polynomial identity.

`differential_map` applies the scalar extension identity for Lie differentials
to the twisted adjoint. Over the algebraic closure the differential of
conjugation by the element witnessing geometric conjugacy intertwines the two
operators by `adjointAt_conj`. Hence `geometric_polynomial` gives the equality
of shifted characteristic polynomials over the ground field. The two moving
determinants are nonzero by semisimplicity, so by
`Stabilization.Conventions.ArchOrbital.trailing_moving` each equals the
trailing coefficient of the corresponding shifted characteristic polynomial,
and the two determinants agree. This is `AuxiliaryDiscriminant.stable`. Combining it at $q$ and $p$ with
`project` at $q$ proves the algebraic assertion.

## Stable rows and the ordinary quotient

Each member of a stable transversal is geometrically conjugate to the chosen
point. Applying the first assertion and taking the positive square root of
the local modulus gives `GeometricTransfer.ArchIntegrals.SameRoots`.
For the identity twist, `Stabilization.Conventions.ArchOrbital.inner_det`
gives norm chart determinant one. Project the denominator to the endoscopic
group. `auxiliaryProjection` supplies semisimplicity there. Apply the assumed
`Ordinary.OrdinaryDiscriminantStatement` to both torus presentations with
the norm absolute value. Induction using `Real.sqrt_mul` commutes the power
$[F:\mathbb R]$ with the square root, giving the stated power of factor IV.
