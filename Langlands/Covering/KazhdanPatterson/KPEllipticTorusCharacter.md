# Character products on the preimages of elliptic tori

Flicker and Kazhdan define the elliptic inner product using the discriminant-weighted
product of two character values on the preimage of an elliptic torus, modulo the center
of the covering group. The module constructs the quotient function
`Langlands.KazhdanPatterson.ellipticTorusCharacterProduct` and proves its measurability.
[Flicker–Kazhdan, *Metaplectic correspondence*, §24, pp. 93–94](https://www.numdam.org/item/PMIHES_1986__64__53_0/)

## Descent and measurability

Let `p : E →* GL_r(F)` be surjective, let `T` be a rational maximal torus, and let
`L = p⁻¹(T)`. The function on `L` is the product

$$
\frac{|D(p(t))|}{|W(T)|}\,\Theta_\rho(t)\overline{\Theta_\pi(t)}
$$

where `p(t)` is regular elliptic, extended by zero everywhere else. Here `D` is the
Weyl discriminant, `W(T)` the rational Weyl group, and `Θρ` and `Θπ` give local character
values in the sense of `HasCharacterValue`. If the two representations have a common
unitary central character, the function is invariant under translation by `Z(E) ∩ L`.
Indeed, a central element projects into the center since `p` is surjective, so translation
preserves the regular elliptic locus and the discriminant. Translation multiplies the
character values by the same unitary scalar, which cancels in the product with the
conjugate. The quotient function is defined by `Quotient.lift`.

When `p` is continuous, the regular elliptic locus in `L` is open and saturated under the
quotient. The two character values are locally constant there by
`BaseChange.isLocallyConstant_of_hasCharacterValue`. The integration weight is continuous
by continuity of the discriminant and the normalized absolute value. The product
therefore descends to a continuous function on the open image in the quotient. Its
extension by zero is Borel measurable.

## Elliptic tori and good regular elements

`isRegularElliptic_of_regular_mem_centralizer` shows that every regular semisimple
point in the centralizer of a regular elliptic element is elliptic. The proof uses
`BaseChange.regularMatrixCentralizerAlgebra` to model this centralizer by the units of
the field obtained by adjoining a root of the irreducible characteristic polynomial.
For a regular point `x`, its characteristic polynomial divides the minimal polynomial
of the corresponding element of this field. The latter is irreducible, and the degree
of the characteristic polynomial is positive, so the characteristic polynomial is
itself irreducible. `finite_elliptic_torus_representatives` restricts the rational torus
finiteness theorem `BaseChange.WeylTorus.finite_of_isRepresentativeSet` to the elliptic
members of the representative set.

For a central cocycle extension, `hasCharacterValue_eq_zero_of_not_good` proves that a
character through a faithful coefficient character vanishes at a point that fails
`IsGoodCoverElement`. Failure gives a conjugate differing by multiplication by a
nonidentity element of the kernel. Conjugation leaves the character value fixed
and multiplication by this kernel element scales it by a scalar different from one.
Together with regular ellipticity on elliptic tori, this gives
`ellipticTorusCharacterProduct_mk_good_regular`. On such a torus the product has the stated
value on the good regular locus and is zero on its complement.
[Li, *La formule des traces pour les revêtements de groupes réductifs connexes. II*, §5.5 and Remarque 5.8.11](https://www.numdam.org/item/ASENS_2012_4_45_5_787_0/)
