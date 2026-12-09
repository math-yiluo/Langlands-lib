# The finite-place spherical intertwining integral in adelic coordinates

Let a projection-preserving isomorphism identify a factor of the adelic cover
at a finite place with a local cover. Suppose the undeformed factor is the
pullback of a scalar value in the local principal series. Its height deformation
is the scalar value of the corresponding unramified twist. The adelic coordinate
integral agrees with the resulting local intertwining integral and has the same
absolute convergence condition in the sense that their integrability is
equivalent.

The evaluation uses a normalized integral splitting and a Hilbert symbol that
is trivial on pairs of units and detects valuations not divisible by the cover
degree when tested against units. Suppose the initial vector is normalized
spherical, the Weyl lift and evaluation point lie in the lifted integral
subgroup, and the twisted inducing character is canonical tame with unramified
central character. When every inverted positive root character has absolute
value less than one at the uniformizer, the integral is the spherical scalar.
Each inverted positive root contributes a ratio of inverse Tate factors times
the additive Haar mass of the local ring of integers.

The proof applies `kpFinitePlaceUnramifiedHeight` and
`unramifiedSectionEquiv_scalarValue` before changing variables in the integral.
The multiplier preserves right invariance under the integral subgroup and
equals one at the identity, so the twisted vector is still normalized spherical.
The intertwiner preserves this right invariance, reducing evaluation to the
identity. The convergent local intertwining formula and
`scalarValue_one_of_hasKPIntertwiningIntegral_spherical` then give the claimed
product.

The local evaluation is Proposition I.2.4, pp. 63–65. The local deformation
and choice of measure in the adelic integral occur in §II.1, pp. 109–110.
[Kazhdan and Patterson, *Metaplectic forms*](https://www.numdam.org/item/PMIHES_1984__59__35_0/).
