# Frobenius norms and the parity of a weight string

`initialWeights` proves `InitialWeightsStatement`. The argument uses only
the tensor presentations, compactness on the Weil group and the explicit
norm diagonal. The application motivating the comparison is the tempered
residual support in AGIKMS, Lemma 7.2.2(2), pp. 122–124.

First embed a vector for the first factor into the column of the tensor
product indexed by zero. The column is injective and intertwines the
first factor action. Triviality on the Deligne factor identifies the
restriction along the norm graph with the plain Weil action. A nonzero
eigenvector therefore gives an eigenvector with the same eigenvalue in
the full representation. The invariant positive definite form from
`WeilSpectrumProof.exists_core_of_isCompact` shows that its eigenvalue
has norm one.

Equality of two twisted basis classes gives a linear equivalence between
the twists. If the eigenvalue on the first side before twisting is \(z\),
the image of the eigenvector has eigenvalue
\(\chi(w)z/\xi(w)\) on the other side before twisting. Both eigenvalues
have norm one, so the twisting characters have equal norms at \(w\).
On geometric Frobenius, the half character has norm \(\sqrt q>1\).
Strict monotonicity of its integral powers gives equality of the
exponents. Cancel the common twist to recover the original Weil class.

Finally `WeilArthurBlock.weights` writes each infinitesimal multiset as a
sum of singletons. The two indices of the shared constituent give equal
integers \(n-1-2j=n'-1-2k\), hence the desired congruence modulo two.
