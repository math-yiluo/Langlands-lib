# Euler matching of pairs under two isobaric weak base changes

`Langlands.Global.CuspidalPairFunctionalEquation.isobaricWeakBaseChangePairMatching`
proves [the cofinite matching statement](IsobaricWeakBaseChangePairMatchingStatement.md)
for the ordinary and contragredient Euler factors.

Each attached spectral system is given by an enumeration of its isobaric multiset.
`exists_equiv_of_map_univ_eq` reindexes that enumeration by the constituent index type.
The product of the constituent Euler polynomials is invariant under this equivalence,
including when the type is empty. The two reindexed sums are cast to the common rank of
the weak base change witnesses. These casts preserve the Euler polynomials and the
underlying multisets. The proof transfers the weak base change identity to the sums
using `IsArithmeticWeakBaseChangeOf.of_sameEulerPolynomials`.
At a spherical place, `IsoClass.HasSpectralSystem.eigenvalues_eq` identifies the
constituent spectra with the spectra from each pair setup, across the two presentation
universes. This construction needs only the supplied attachments to define the spectra
of each family, so no constituent needs to be selected from a partner family.

At almost every base place \(v\), all the pair setups are spherical at the relevant places.
`HeckeCharacter.cyclicNormKernelUnramifiedOrder` gives a common residue degree \(f\) for
places \(w\mid v\), ramification index one, and a primitive root
\(\zeta=\kappa_v(\varpi_v)\) of order \(f\). If there are \(g\) places above \(v\), the
degree formula gives \([E:F]=gf\). The residue-cardinality formula gives
\(q_w^{-z}=(q_v^{-z})^f\).

The multiset of products \(\alpha\beta\) is additive in either constituent spectrum
and commutes with powering. Thus the sum of the upper pair spectra at each \(w\)
is obtained by raising the sum of the lower pair spectra to the \(f\)-th power
entry by entry. The products retain the multiplicities of both original spectra.
The spherical factor lemmas `spherical_factors_one` and
`spherical_factors_of_unramified_twist` express the local factors as reciprocals
of Euler denominators. In the ordinary denominator the twist multiplies the
spectral point by the twist's uniformizer value. Evaluating Mathlib's
factorization of \(X^f-x^f\) at \(1\) gives
\(\prod_{j<f}(1-\zeta^j x)=1-x^f\). The equivalence `finProdFinEquiv` groups the
\(gf\) exponents into \(g\) repetitions of that factorization. The proof applies it
to \(x=\alpha\beta q_v^{-z}\) for every occurrence of a tensor parameter and uses
`numberFieldProductFactors_finite` to group the upper factors by place.
For the contragredient factors, the contragredient spectrum lemma gives the inverse
parameters and the twist formula gives the inverse primitive root. Inversion commutes
with powering, so the same product calculation applies.

The proof uses Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced Theory
of the Trace Formula* (1989), Chapter III, Definition 1.1 and (1.1), printed p. 199,
the unramified pair Euler factor in §2, printed p. 200, and the root-of-unity product
in the proof of Theorem 3.1, printed p. 201. The argument applies that finite-place
calculation to the multisets of constituents of two supplied isobaric weak base changes.

Source `arthur-clozel-1989-base-change`, SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
