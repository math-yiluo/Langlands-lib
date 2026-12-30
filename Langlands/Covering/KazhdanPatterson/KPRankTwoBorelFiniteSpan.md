# Finite spans after removing determinant characters

The finite span argument of `KPRankTwoCompactSections` extends to tests with finite-dimensional left translates at infinity. The parameter and the determinant character can both vary.

`CompactDeterminantLift.compactRestrictions` combines two uniform bounds from `AdelicNormalizedConvolutionCompact`. The infinite compact restrictions of the normalized convolutions belong to a common finite-dimensional space $E$. On the finite side one open subgroup fixes all the convolutions on the right. The finite projection of the Iwasawa compact meets just finitely many left cosets of that subgroup, by local constancy and compactness. Evaluate a tuple of elements of $E$, indexed by these cosets, at the coset and infinite projection of a compact element. Right invariance identifies the restrictions to any fixed translate of the compact with elements of the image of this linear map.

`exists_det_one` writes each point as $p(q)bu$ with $u$ compact of determinant one. Iwasawa decomposition of both the point and $b$ first gives $p(q_0)bt$. The multiplier $m$ at the identity lifting the determinant of $t$ satisfies $bm=p(d(t))b$. Absorb this parabolic factor into $q_0$ and use $u=m^{-1}t$.

`convolution_span_leftFinite` fixes these decompositions. Normalized convolution preserves the parabolic transformation law. In the untwisted section the determinant of the parabolic factor cancels and the compact factor contributes one. Only the inverse character value at $\det b$ remains as a scalar on each compact restriction. Multiplication by the common half-modulus at $q$ and evaluation at $u$ therefore realize all the untwisted sections in the image of one finite-dimensional space.
