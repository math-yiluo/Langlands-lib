# The kernel of the adelic scalar power modulo principal ideles

The relation on central characters in Flicker and Kazhdan, *Metaplectic
correspondence* (1986), §6, pp. 60–61, prescribes values on scalar powers.
The following construction checks consistency of these values with the
coefficient character and the rational splitting. It is derived from
`adelicScalarPowerHom` and Kummer descent.

## Passing from the places to the ideles

`hasProd_kpPlaceIdeleInclusion` expresses an idele as the limit of finite
products of its one-place components. For the adele underlying an idele, fix
the cofinite set of places at which it is integral. Each finite truncation
retains integrality there, since the omitted entries become one. On this
fixed restricted product the topology is induced from the product of all
completions. Each coordinate is eventually constant with the desired value.
Apply the same argument to the inverse to obtain convergence in the units.

Hence any continuous homomorphism to a Hausdorff commutative monoid which
kills each local $n$-th root of unity kills every idele of exponent dividing
$n$. Suppose $K$ contains a primitive $n$-th root and $x^n$ is the principal
idele of $a$. Projecting to finite completions supplies all local witnesses
for `LocalGlobalUnitPowers.exists_pow_eq_of_eventually_pow`, giving $b^n=a$
in $K^\times$. For a group-valued homomorphism as above, dividing $x$ by
the principal idele of $b$ shows their images are equal.

## Compatibility with the rational splitting

Use the number field cover and the Steinberg defect condition of
`KPTraceAdelicScalarPower`. Write $L$ for the scalar power map and $i$ for
the coefficient inclusion. `WeilHilbertSymbol.adelicCoefficientScalarPower`
is the central homomorphism

$$ (\xi,x)\longmapsto i(\xi)L(x),\qquad
   (\xi,x)\in\mu_n(K)\times\mathbb A_K^\times. $$

Assume Hausdorff topological group structures on the local covers with local
homeomorphism projections and open lifted levels almost everywhere. Then $L$
is continuous and kills the local roots of unity by `adelicScalarPower_place`,
since the normalized section is taken at the identity. If $x^n$ is principal
as above, the preceding argument and `adelicScalarPower_principal` yield
$L(x)=\sigma(aI_r)$ for any rational splitting $\sigma$.

For $r>0$, if $i(\xi)L(x)=\sigma(aI_r)$, projection and injectivity of the
scalar embedding give exactly this principal power condition. Consequently
$\xi=1$. If $\omega$ is a continuous complex character of the ideles trivial
on principal ideles and all inserted local $n$-th roots, the same descent
gives $\omega(x)=1$. This proves `adelicCoefficientScalarPower_rational`.
The conclusion concerns rational scalars. Extending characters to the whole
center also requires control of the positive split scalars and continuity
on the image.
