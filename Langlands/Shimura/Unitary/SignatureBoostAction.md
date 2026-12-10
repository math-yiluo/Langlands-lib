# The split-signature action in rectangular coordinates

Let \(J=\operatorname{diag}(1,-1)\) on the sum of the two complex coordinate
spaces. It defines the matrix group given by \(g^*Jg=J\).
In the notation of `SignatureBoostFactorization`, write \(P(B)\) for the
Hermitian representative of a rectangular matrix \(B\). The action
`signatureBoostAction` sends \(B\) to the rectangular coordinate of \(gP(B)\).
The compact right factor does not affect that coordinate. Applying the
factorization to \(hP(B)\) therefore proves the composition law, with the
inverse obtained from \(g^{-1}\). The smoothness proof composes left
multiplication and the smooth map \(B\mapsto P(B)\) with the normalization
at a point where the lower-right block is invertible.

The frame `signatureBoostFrame B` consists of the negative columns
\(Q(B)=\binom{B}{(1+B^*B)^{1/2}}\) of \(P(B)\), so \(Q(B)^*JQ(B)=-1\).
Taking negative columns in the factorization of \(gP(B)\) gives
\(gQ(B)=Q(g\cdot B)v\), where \(v\) is the left-polar unitary of the
lower-right block of \(gP(B)\). Lean proves the frame identities by matrix
block multiplication and the square root identity.
