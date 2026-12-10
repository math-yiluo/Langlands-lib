# Compact-finite equivariant sections from Haar averaging

Let \(i\colon M\to K\) be a continuous embedding of compact Hausdorff groups,
and let \(\sigma\) be a continuous action on a complex Hilbert space \(V\).
For a fixed \(w\in V\), the map from scalar weights to sections is
\[
  A(b)(k)=\int_M b(k i(m))\,\sigma(m)w\,d\nu(m).
\]
Continuity follows by currying the continuous integrand and composing with
`compactBochnerIntegral`. Left invariance of \(\nu\) gives
\(A(b)(ki(m_0))=\sigma(m_0^{-1})A(b)(k)\). Left translation commutes with
\(A\), so the image of the span of the left translates of \(b\) is the
span of the left translates of \(A(b)\).

For \(w\ne0\), the real part of \(\langle w,\sigma(m)w\rangle\) is positive
at the identity. Urysohn's lemma supplies a nonnegative cutoff on \(K\)
that equals one at the identity and vanishes on the image of the set where
this real part is nonpositive. The real part of the resulting averaged
coefficient has positive Haar integral by continuity and positivity on
nonempty open sets. Thus \(b\mapsto A(b)(1)\) is a nonzero continuous map.

The density theorem `dense_finiteWeights_of_haar` gives a finite-translation
weight in the open set where \(A(b)(1)\ne0\).
`exists_compactFiniteCovariantSection` returns its continuous covariant average
and the finite-dimensionality of the average's left-translation span.

Multiplying a vector-valued section by a power of a scalar finite-translation
weight preserves finite translation span. Each translate of the product is
the pointwise scalar multiplication of the corresponding translates, and the
bilinear image of two finite-dimensional spaces is finite-dimensional.
