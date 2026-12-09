# Holomorphy of Borel intertwining integrals restricted at finite places

The module defines `kpPlaceSetIntertwiningIntegral` by restricting the coordinate integral defining
`borelIntertwiningIntegral` to the vectors that are integral outside a finite set `S` of finite
places. It uses the product of copies of the supplied Borel measure `μ` and treats positive matrix
sizes and an arbitrary permutation. The two analytic theorems assume that `μ` is an additive Haar
measure, that `l` is the real exponent of the power-center character `ω`, and that the section in
the second realization has inducing character extending `ω`. The evaluation points have images
integral outside `S`.

`integrableOn_kpPlaceSetIntertwiningIntegrand` proves absolute integrability when `l + Re ν` is
strictly decreasing. The point at which the section is
evaluated projects to `P_w⁻¹ n(Y) p(g)`, integral outside `S`. The spherical bound for the section
and the norm of the flat twist combine into the Iwasawa weight with exponents
`l + ρ + Re ν`. The bound for right translations by a compact set, applied to the singleton
`{p(g)}`, bounds this weight by a constant times the weight at `P_w⁻¹ n(Y)`. The adelic
Gindikin–Karpelevich estimate on the restricted coordinates makes the latter bound integrable.

`differentiableOn_kpPlaceSetIntertwiningIntegral` proves complex differentiability on the same
open chamber. For each coordinate vector the flat twist is entire. The sum of the norms at
the vertices of a small parameter box bounds the integrand throughout the box and is integrable
by the first theorem. Differentiability then follows by differentiation under the integral.

The restricted integral is an adelic form of the local convergence input for the factorization of
Borel intertwining operators in Kazhdan and Patterson, *Metaplectic forms*, Proposition II.1.2,
pp. 109–110. The common strictly decreasing chamber implies positivity on the inverted roots as
in Proposition I.2.3(b), pp. 62–63, and Proposition I.6.1, pp. 102–103. For the long permutation,
which inverts every positive root, these conditions are equivalent. The Lean proof uses the
spherical-weight estimate for the adelic coordinate integral.
