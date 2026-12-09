# The finite-place long integral in local spherical coordinates

`kpLocalLongIntertwiningAtOne_eq_integral_kpInversionMeasure` identifies the
adelic expression at a finite place with the standard local integral used in
Kazhdan–Patterson, Propositions I.2.3–I.2.4, pp. 62–63. This coordinate comparison
relates the local calculation to the tensor factorization of Proposition II.1.2,
p. 110.

The lift `kpFinitePlaceLongWeylLift` is the image of the adelic local coordinate
section on the longest permutation matrix. The two inversion-root predicates
define the same matrix positions. Reindexing along their equivalence preserves
the product of the copies of the given Haar measure. The coordinate maps give
upper unitriangular matrices with the same entries. Their lifts agree under
`kpFinitePlaceCoverEquiv` by the uniqueness of the upper unipotent splitting.
Transporting the Weyl representative through the same equivalence identifies
the two integrands.

`kpLocalLongIntertwiningAtOne_eq_prod_rankOneFactor` evaluates the transported
integral when the local data are normalized, the Weyl lift belongs to the
lifted integral subgroup, and the transported scalar section comes from a
normalized canonical tame spherical vector. With the torus cocycle and the
tame pairing hypotheses, the root norms give the convergence condition of
`exists_hasKPIntertwiningIntegral_coordinate`. The spherical value of that
intertwiner is the product over the inverted roots, with each factor carrying
the mass of the local ring of integers for the chosen additive Haar measure.
