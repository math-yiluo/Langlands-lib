# The compatible prime-local action scheme

Kottwitz's relative construction over the ordinary moduli of polarized
abelian schemes imposes the order relations, the involution condition and
the determinant condition on a scheme of endomorphisms (§5).
`primeLocalRelativeActionLocus` takes a locally Noetherian base over
\(\mathcal O_K\otimes\mathbb Z_{(p)}\), an abelian scheme with an actual
map to its dual, and a separated, locally finite type relative
endomorphism representative on locally Noetherian tests.

The finite basis of the integer order gives the scheme of actual actions
and its universal action. The closed Rosati and determinant loci on that
scheme are intersected by a fibre product. For the determinant locus, a
lift of each basis element of the prime-local order acts as a unit multiple
of that element after localization. The determinant comparison accounts
for those units.

The resulting inclusion into the actual action scheme is a closed
immersion. In particular, the composite to the original base is separated
and locally of finite type. A map into the actual action scheme factors
through this inclusion exactly when the pullback of its universal
localized action has the prescribed determinant and satisfies the Rosati
equation for the pulled-back map to the dual. This criterion applies to
every scheme test of the inclusion.

On a locally Noetherian test over the original base, the canonical
comparison between a direct and a successive pullback identifies their
actions and dual-valued maps. The Rosati equations are preserved by
contravariance of the dual. Applying the Lie functor to the comparison
conjugates the matrices on the free Lie charts, which preserves the
determinant polynomial. `primeLocalRelativeActionLocusHomEquiv` therefore
identifies maps into the locus with the compatible integer-order actions
on the direct test family. The equivalence commutes with restriction of
actions along test maps.

Reference. R. E. Kottwitz, *Points on Some Shimura Varieties over Finite
Fields*, J. Amer. Math. Soc. **5** (1992), §5, pp. 389–392.
