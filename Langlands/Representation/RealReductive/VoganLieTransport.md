# Cartan identification and ambient real gradings

For two Cartans $K,H$ of $Q$, `TransportsBases` says that along a Lie
isomorphism $t:K\to H$ one can pull back the weights of any weight
basis for $H$ in a finite dimensional representation of $Q$ in the
specified universe, obtaining a weight basis for $K$ with the same
indexing. The definition takes small finite index types. For a finite
dimensional complex Lie algebra with two split Cartans and parameters
giving the same central character, `exists_transportsBases` extracts
such a map from `exists_jacquet_identification`. It matches the parameters
and is induced by an automorphism of the Lie algebra.

For a Lie map $j:Q\to L$ into a finite dimensional algebra in the
representation universe, two consequences concern grading directions.

* If $jX$ belongs to the derived algebra, so does $j(tX)$. Otherwise
  take a linear functional on $L$ killing the derived algebra but
  nonzero on $j(tX)$. Let $Q$ act on $L$ by its composite with $j$ acting
  as scalars. Transport of any basis would give a nonzero eigenvalue
  for the zero operator at $X$.
* Suppose $L$ has an adjoint weight basis for $H$ along $j$ and
  $\mathrm{ad}(jX)$ admits a diagonalization with real entries. The
  weights at $tX$ are real, and they give another diagonalization at
  $jX$. Reindex by a finite ordinal before applying the transport,
  restore the original indexing and apply `IsRealAdBasis.real_eigenvalue`.
