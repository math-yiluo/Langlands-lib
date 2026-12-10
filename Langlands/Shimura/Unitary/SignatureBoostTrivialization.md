# Rectangular coordinates and the compact factors

For finite index types \(\alpha\) and \(\beta\), the subgroup
`signatureSplitUnitary α β` consists of matrix units preserving
\(J=\operatorname{diag}(1_\alpha,-1_\beta)\). `signatureBoostTrivialization`
gives a homeomorphism from
\(\operatorname{Mat}_{\alpha,\beta}(\mathbb C)\times
U(\alpha)\times U(\beta)\) to this group by
\((B,u,v)\mapsto P(B)\operatorname{diag}(u,v)\).

`SignatureBoostFactorization` recovers the rectangular block \(B\) from
the negative frame. It identifies the diagonal blocks of \(P(B)^{-1}g\) with
the ordinary unitary factors and proves that multiplying them by \(P(B)\)
recovers \(g\). This also gives uniqueness, since the negative frame recovers
the same \(B\) from each such product. Continuity of the forward map follows from
the smooth boost and the matrix entries of the block diagonal inclusion.
Continuity of the inverse uses the smooth coordinate at matrices whose lower
diagonal block is invertible, a property of all matrices preserving \(J\).
Inversion of the boost and extraction of the two residual blocks are continuous.
