# Transport of stable orbital sums to the Harris norm-one realization

`harrisNormOneStableOrbital` proves `HarrisNormOneStableOrbitalStatement`.
It uses the same topological group isomorphism as the transport of the
ambient Haar measure. For each normalized representative, the induced
isomorphisms on the centralizer and its left coset space push forward
both measures. Compatibility follows from the change of variables in
the quotient integration formula. The inverse image of the whole
centralizer under the isomorphism is the whole source centralizer, so the
total mass is preserved.

The change of variables for the orbit integral then identifies the
restricted norm-one integral with the integral of the restriction of the
Harris test function. Covariance extracts the character of the positive
central scalar used in normalization. Equality of the multipliers in the
stable class gives the same scalar for each representative, and
distributivity takes it outside the finite signed sum.
