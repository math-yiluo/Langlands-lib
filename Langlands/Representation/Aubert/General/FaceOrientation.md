# Orientation of a face indexed by removed roots

For an embedding $e:I\hookrightarrow J$ of finite linearly ordered sets let $B=J\setminus e(I)$. A set of removed roots $s$ on the smaller side corresponds to the set $F(s)=B\cup e(s)$ on the larger side. This raises degree by $|J|-|I|$ and sends the complementary set of retained roots to its image under $e$.

`faceSign` multiplies the sign of the inversions of the order on $s$ under $e$ by the product, for $i\in s$, of the signs counting elements of $B$ before $e(i)$. All factors are nonzero. `faceSign_insert` shows that multiplying by this coefficient intertwines the two signed insertion rules. In the inversion product the proof separates the row and column incident to the inserted element. For every other element, the corresponding pair of factors converts its contribution to the first insertion sign to its contribution in the embedded set. The remaining factor accounts for $B$.

This extends the inversion calculation for permutations in `Twisted.OrientationProof` to the embeddings needed to compare the Levi and ambient complexes of AGIKMS, Appendix B.1–B.2. The embedding need not preserve the chosen orders.
