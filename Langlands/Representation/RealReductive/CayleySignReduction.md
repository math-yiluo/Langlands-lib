# Removing the support condition from the sign criterion

Consider a relative family $F$ of strongly orthogonal real roots, with
$B$ the image of the compact Cartan signs and $B^\circ$ its binary
annihilator. `hasCayleyDecomposition_of_signDual` proves the transformed
Hilbert decomposition for imaginary induction of irreducible discrete series
on full real points under the following assumptions.

* The relative parity eigenvalues occur in the inducing representation.
* The compact vector is a series vector for that representation.
* The parameter vanishes on the selected coroots.
* The complex dimension of the commutant is at most $|B^\circ|$.

The proof removes any need to assume that the forms in $B^\circ$ jointly
detect every coordinate. Write $B'$ for the sign image after deleting
index $i$. By definition the Cartan and all remaining root characters
are unchanged. Thus `splitSign` sends $B$ linearly and injectively to
$\mathbf F_2\times B'$ by recording the deleted coordinate and all the
others separately. Suppose $e_i\in B$. Lift a point of $B'$ by using its
compact Cartan representative, then adjust the $i$th coordinate by adding
a multiple of $e_i$. This proves surjectivity. Since $|B|=2|B'|$ and
the number of roots also drops by one, `card_signDual_mul_card_compactSigns`
shows that $|(B')^\circ|=|B^\circ|$.

Induct on the number of selected roots. If all coordinate vectors lie
outside $B$, `noSingleFlip_iff` and `noSingleFlip_iff_signDual` supply
the support required by `hasCayleyDecomposition_of_supported_signDual`.
This also handles the empty family. Otherwise delete an index with
$e_i\in B$. The same series vector and parameter conditions hold, relative
parity is preserved by `hasRelativeParity_eraseRoot`, and the cardinality
identity preserves the commutant bound. Apply the induction hypothesis.
