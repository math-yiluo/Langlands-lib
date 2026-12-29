# Jacquet grading from the character frequency

Write \(w\) for the long representative and \(A=\operatorname{Ad}(w)\).
The subgroup \(U\) is closed since conjugation by \(w^{-1}\) identifies it
with the nilradical subgroup of \(B\). Apply `subgroupCharacterDifferential`
to get a real linear frequency \(f\) for \(\chi\). On the nilradical of
\(B\), conjugation of the exponential gives
\[
 \chi(w\exp(Z)w^{-1})=\exp(i f(AZ)).
\]
Consequently \(f\circ A\) is nonzero on each simple root space by
genericity. It vanishes on nilradical brackets because the one-parameter
groups of the transported vectors lie in \(U\).

Choose \(D\) with simple-root coordinates all one in the orthogonal
complement of the split centre. Apply `principalBracketPairing` and
transport its conclusions by \(A\). For the element \(AD\) and the
frequency \(f\), `gradedBracketPartners` gives ordered homogeneous
vectors and partners dual within each degree. In the strict upper
triangle, equal degrees give zero by duality. Unequal degrees give a
bracket of degree greater than one, so the frequency vanishes there as
well. Multiplying \(f\) by \(i\) gives a complex-valued real linear
functional whose values are the character
derivatives along the chosen flows.

Finally, pull the span of the chosen vectors back along \(A\). It
contains every positive integral eigenspace for \(D\). A positive root
has positive integral value on \(D\), equal to the sum of the coefficients
in its simple-root expansion. Thus the pulled-back span contains each
positive root space, hence the nilradical.
