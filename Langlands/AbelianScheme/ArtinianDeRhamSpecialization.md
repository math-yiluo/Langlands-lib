# Specialization of degree-one pullback on finite affine covers

The pullback by a reduced abelian homomorphism on the actual quotient schemes
uses a finite affine refinement of the source cover on which the morphism is
compatible with the target cover. Ordinary pullback on the quotient refinement,
followed by the inverse of its source restriction isomorphism, defines
`specializedDeRhamPullbackH1` on the original quotient covers.

`scalarPullbackH1_deRhamPullbackH1` compares this map with the corrected pullback
between the thicker de Rham modules. After restricting to the quotient of the
source refinement, both definitions are the ordinary pullback of the
specialized class. The correction contracts with a difference that vanishes
in the quotient. Injectivity of restriction gives the identity on the
original quotient cover. This is the specialization of the local comparison in
Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, 14 March
2021 revision, Proposition 2.1.6.4.

Every finite cover refines its doubling by inversion, by sending each chart to
its original copy. The quotient comparison on this larger cover is already a
linear equivalence. The specialization identity for the refinement identifies
it with the comparison on the original cover. This gives
`deRhamH1QuotientEquiv` for an arbitrary finite cover and surjectivity of the
cohomology class map, since a tensor over the quotient is represented by
`1 ⊗ z`.
