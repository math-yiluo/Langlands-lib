# Signed affine labels for continued relative Eisenstein series

The module `Langlands.Global.AdelicRelativeEisensteinGenericAffineLabelsProof` proves
`RelativeEisensteinGenericAffineLabelsStatement` as the theorem
`relativeEisensteinGenericAffineLabels`. For standard parabolics
\(P_I,P_R\subseteq P_Q\), the labels of the \(P_R\)-constant term of the relative
series come from the regular Bruhat expansion. They are then continued to
imaginary parameters. This is the relative version of the exponent argument in
Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein
series*, §6, printed pp. 321–323, used on the Levi on printed p. 324.

## Proof

1. *Reference compact.* `referenceIwasawaCompact` supplies a compact \(L\) that is
   Iwasawa for the minimal parabolic and whose intersections with all standard Levis
   are maximal. `relativeEisensteinCompactContinuation` writes the given series,
   translated on the right by an infinite element \(s\), as a finite sum
   \(\sum_j e^{\ell_j(\lambda)}S_j(\lambda)\). Here each \(S_j\) is a continued relative
   series at \(L\) of a square-integrable form \(\phi_j\). The identity holds on the
   common domain \(D_0\), the intersection of the original domain with those of the
   \(S_j\) given by `relativeEisensteinGenericLeviExpansion`. The imaginary trace of
   \(D_0\) is open and dense in every chart.
2. *Meromorphy of constant terms.* `relativeEisensteinConstantTermMeromorphy` makes
   each constant term of \(S_j\) integrable and meromorphic. Constant terms commute
   with right translation (`constantTerm_translate`) and with finite sums of
   integrable functions. So \(\lambda\mapsto E_R(\lambda)(g)\) is meromorphic on
   \(D_0\).
3. *Regular labels.* For each \(j\), `relativeEisensteinRegularAffineLabels` gives
   signed affine labels at \(L\) and polynomial-orbit expansions above a threshold.
   `exists_intrinsicRegular_of_ambientRegular` compares this threshold with the
   intrinsic regular cone of the series. The labels of all \(j\) are concatenated
   into one list. Right translation preserves polynomial orbits
   (`polynomialOrbit_translate`), and so does multiplication by the constants
   \(e^{\ell_j(\lambda)}\). So on a nonempty open regular patch, the constant term of
   \(E\) is a sum over the concatenated list.
4. *Continuation.* `exists_constantTerm_polynomialOrbit_of_regularAffineLabels`
   transfers the regular-patch expansion to every imaginary parameter in \(D_0\).
   It uses the meromorphy of step 2 and automorphy at those parameters.
5. *Signs.* The edge signs concern the labels alone, so the concatenated list keeps
   them. `hasRelativeAffineEdgeSigns_of_hasAffineEdgeSigns` converts the family form
   `HasAffineEdgeSigns` into `HasRelativeAffineEdgeSigns` of the statement. For
   indices \(R\not\le Q\) the statement asks for nothing, and the list is empty.

## Provenance

Derived. Lapid reads the exponents off the constant-term formula of Proposition 4 and (12)–(13)
in the regular chamber and continues them meromorphically. The proof here follows that outline.
The comparison with a reference compact (step 1), the common generic domain \(D_0\), and the
transfer of labelled expansions from a regular patch to the imaginary parameters (step 4) are
internal steps. They are needed because the hypotheses give the continued series only on an open
dense set of imaginary parameters and for an arbitrary compact \(K\) with the stated properties.
