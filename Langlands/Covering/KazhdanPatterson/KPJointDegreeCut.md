# Restriction of a word to a determinant class

`kpJointDegreeCut d a f` agrees with \(f\) where the multiplicative degree \(d\) has value \(a\) and is zero elsewhere. The following consequences of the convolution and orbital integral definitions allow one to keep a single determinant class when using fixed central character tests.

* `kpJointDegreeCut.insertWord` assumes that each letter is supported over one degree in a commutative group. Inserting the word into the degree-one part of a function gives the part of the inserted function of degree the product of the letter degrees. The induction compares integrands. At the head of degree \(s\), the translated argument has degree \(s^{-1}d(y)\) wherever the head letter is nonzero.
* `kpTraceCornerLetter.degree` gives this support property for a real-scaled double coset and its adjoint when the degree is trivial on the level. The adjoint has inverse degree.
* `kpTraceDeterminantDegree.pow_injective` uses `mem_unitGroup_of_pow_mem` to see that the positive power map is injective on field units modulo integral units.
* `KPHeckeIntegralIdentity.degreeCut` preserves a local orbital identity for a lift projecting to \(x^n\) when the ordinary test is restricted to determinant degree \(a\) and the covering test to projected determinant degree \(a^n\), for \(n>0\). Conjugation preserves degree, and injectivity makes the two restrictions agree on whether the integrands are retained. For each quotient measure, the result follows from the given equality or vanishing of both integrals.
