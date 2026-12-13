# Right derivatives and compact words for the shifted Laplacian

For the compact-finite vectors of an irreducible unitary representation of a
finite central cover, `coverInverseWord` assigns the identity to the empty word
and sends a word with head $X$ and tail $w$ to $W(w)(-d\pi(X))$. The minus
sign comes from inversion, and each new derivative acts on the orbit vector
before the operators already present.

* `coverRayleighLaplacian_commute` proves compact equivariance for the positive
  Laplacian in an adapted orthonormal basis. Project the compact element to the
  base, apply `coverCompactFiniteKAction_lie` and use the orthogonal matrix
  identity from `KFiniteLaplacian` to cancel the change of basis in the sum of
  squares.
* `shiftedPower_mem_coverInverseWord_span` assumes inner type and a minimal
  parabolic pair, with Haar measures on the cover and its maximal compact
  subgroup, the latter normalized. The scalar Casimir identity of
  `CoverRayleighCasimir` expresses the Laplacian as a scalar minus a weighted
  sum of squares. Each nonzero weight belongs to a compact direction.
  The span of the words is stable under right multiplication by each negative
  compact generator, so it contains every power of the identity plus the
  Laplacian.
* For a Jacquet eigenquotient with minimal parabolic pair,
  `rightWord_frobeniusCompactTest` identifies the right derivative of the
  compact Frobenius coefficient at $k$ with the Jacquet projection of
  $W(w)\pi(k^{-1})v$. To differentiate an algebraic coefficient, restrict it
  to a finite compact-stable space through the vector. The graph lemma of
  `CoverCompactFiniteBlock` puts the derivative there too. Orthogonal projection
  gives a continuous extension from the image of this space in the Hilbert
  representation. Compose it with the exponential orbit derivative and use
  uniqueness of the pointwise derivative at each step of the word.
