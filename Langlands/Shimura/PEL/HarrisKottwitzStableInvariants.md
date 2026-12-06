# Matrix invariants of Harris stable conjugacy

`multiplier_eq_of_isStablyConjugate` and `charpoly_eq_of_isStablyConjugate`
record invariants of complex conjugacy for the real Harris points. Under
the explicit complex splitting, the first matrix factor at each real place
restricts to `pointMatrices`. The proof checks this on pure real tensors
under scalar extension to \(\mathbb C\), then extends by additivity.
The theorem `scalarGroupSplitting_pointsMap_real` assembles these matrix
coordinates with the original multiplier viewed as a complex unit.
Conjugacy therefore preserves the placewise characteristic polynomials,
as well as the multiplier in the central \(\mathbb C^\times\) factor.
The roots and multiplier determine the spectral criterion for ellipticity,
which is consequently constant on a stable class.

`harrisKottwitzCompactSpectrum` constructs a point of the definite unitary
group with the characteristic polynomials of the normalized elliptic point
at all real places. Normalization divides each matrix by the positive
square root of the absolute multiplier. The spectral scaling identity
moves its roots to the unit circle. Enumerating the roots with multiplicity
gives the diagonal entries of the definite unitary point.
`compactCentralizer_volume_pos` proves that every Haar measure on its
centralizer has positive and finite total mass, using compactness of the
definite group and closedness of the centralizer.

`isClosed_sliceCentralizer` uses the twisted-centralizer equality with
trivial twist. It cuts out the subgroup as the closed locus where
\(g^{-1}\gamma_1g=\gamma_1\) in the norm-one group, for the normalized point
\(\gamma_1\). These algebraic and topological facts apply to the real
centralizers and stable classes in the orbital formula of R. Kottwitz,
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), Lemma 3.1, printed p. 659 (PDF p. 7).
[Original article](https://doi.org/10.1007/BF02100620)
