# Galois conjugation of an integral pinning comparison

Let \(K/k\) be a field extension and let \(G/k\) have a Galois-compatible
pinning \(P\) over \(K\). Let \(M\) be an affine pinned model over a
ring isomorphic to \(\mathbb Z\). Extend it first to a ring \(R\) and
then to \(K\), and write \(e\) for a pinned identification of the
resulting group with \(G_K\).

`AffinePinnedModel.exists_pinned_conjugation` compares two actions
in these coordinates. For every \(k\)-automorphism \(\sigma\) of \(K\)
there is a pinned automorphism \(a\) of the field fibre of the model
such that
\[
  \sigma_G(e(x))=e(a(y))
\]
whenever the projections of \(x,y\) to the original integer model
satisfy \(\bar y=\bar x\circ\operatorname{Spec}(\sigma)\).
Here \(\sigma_G\) denotes `rationalConjugate` for the given \(k\)-form.
The automorphism \(a\) is independent of the points.

The construction `conjugateGroupIso` applies the comparison of
`Descent.ConjugateComparison` to \(e\). On the source side the
composite base map from the field to the integer model is fixed
because ring homomorphisms out of the integers are unique. On the
target side the automorphism fixes \(k\). Denote the resulting
isomorphism by \(u\).

Two calculations show how \(u\) acts on the pinning.

* For the torus, undo the two canonical split-torus identifications
  on the source and use the descended torus of \(P\) on the target.
  The square now involves inclusions pulled back from the two
  original bases. Conjugation preserves this square by naturality.
  Restoring the identifications gives `conjugateGroupIso_square`.
* For a chosen simple-root vector, project its dual-number point
  through the two scalar extensions. Each projection is obtained by
  applying the coefficient map to both entries of the dual number.
  Their composite comes from the integer ring and is fixed by
  \(\sigma\). The comparison formula on these test points identifies
  the differential of \(u\) on the vector with the semilinear
  Galois image of its image under \(e\). Compatibility of \(P\)
  gives the vector indexed by the Galois permutation, as recorded
  in `conjugateGroupIso_vector`.

The vector criterion `SplitPinning.isoOfRootVectors` therefore applies
to \(e^{-1}\circ u\). Its simple-root permutation is the one on \(P\)
transported back along \(e\). This gives \(a\) with \(e\circ a=u\).
The same comparison formula, now applied to ordinary field points,
gives the displayed equality.

For a nonarchimedean local field \(F\), take \(k=F\),
\(K=\texttt{inertiaFixedField}\ F\) and
\(R=\texttt{fixedFieldIntegers}\ F\).
`GaloisCompatiblePinningData.compatibleAction` supplies
`SplitPinning.IntegralRealization.CompatibleAction` for every
integral realization of the given pinning and every \(\sigma\).
