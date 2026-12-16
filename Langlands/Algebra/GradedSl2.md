# Bounded even weights for the two generators of sl₂

Let \(V\) be a vector space over \(k\), with a direct sum grading \(V_n\)
indexed by the integers and supported in \([-d,d]\). The predicate
`IsGradedSl2 A E F d` takes `A n` to be \(V_n\), requires \(E,F\) to
shift the degree by \(+1,-1\) respectively, and requires
\((EF-FE)x=2n x\) for every \(x\in V_n\). Thus \(H=EF-FE\) satisfies
\([H,E]=2E\) and \([H,F]=-2F\) by the degree shifts. No nonvanishing
condition is imposed on this action.

Both statements assume finite dimension and characteristic zero or
characteristic strictly greater than \(2d\).

* `GradedSl2SplittingStatement` says that \(F\) is injective in each
  positive degree and \(E\) in each negative degree. For \(n\ge 0\) it gives
  \[
    V_n = F V_{n+1} \oplus (V_n\cap\ker E).
  \]
  The whole kernel is the sum of its pieces in nonnegative degrees, and
  its dimension equals \(\dim V_0\).
* `GradedSl2SemisimplicityStatement` asserts `Sl2CompletelyReducible E F`.
  Every subspace stable under both generators has a complementary subspace
  stable under both. This tests every invariant subspace, with no initial
  grading condition on it. Stability under both implies stability under
  their commutator.

## Origin and bounds

These are linear algebra statements motivated by Ngô Bảo Châu, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010),
§1.1 p. 8 and §1.2 pp. 9–10, especially the principal representation and
Borel decomposition around Lemma 1.2.1, `ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
Here \(n\) is half the eigenvalue label of \(H\). In the principal action
it is root height, with \(d\) the largest absolute height or zero if there
are no roots. Ngô's hypothesis in the nonempty case is \(p>2(d+1)\)
in positive characteristic. The bound in this module is for the linear
algebra step alone.

The reason for the bound can be seen on a nonzero vector \(v\) of positive
degree \(m\). For the largest \(r\) with \(E^rv\ne0\), commuting \(F\)
past \(E^{r+1}\) gives
\(E^{r+1}Fv=(r+1)(2m+r)E^rv\). Both factors are between 1 and \(2d\).
This suggests inverting \(EF\) on positive degrees, splitting off the
vectors killed by \(E\), and applying the reversed argument on negative
degrees. A highest vector in degree \(n\) generates a string with raising
coefficients \(j(2n-j+1)\) for \(1\le j\le 2n\), again units in this range.
These observations explain the generalization from the principal action.
This file states the two results without proofs.
