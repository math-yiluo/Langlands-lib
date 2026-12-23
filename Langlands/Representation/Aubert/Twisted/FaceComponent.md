# The unsigned square on a conjugated face

`FaceAction` equips a comparison from `General.FaceEdge` with two
automorphisms of parabolic families. The ambient automorphism \(\theta\)
preserves the coarse parabolic and its radical and induces the inner
automorphism in the Levi chart. The root permutations commute with the
embedding. For the conjugating representative \(n\), we require
\(p=n^{-1}\theta(n)\) to belong to each parabolic on the face.

For any intertwiner \(T:X\to Y\) over \(\theta\), `restricted` transports
the normalized Jacquet coefficient. `staged` transports the term on the
Levi and induces the result back. `component` shows that the term
isomorphism carries this operator to transport on the ambient term at
the corresponding cut. This is the part before orientation signs in
the comparison with AGIKMS Appendix B, §§B.4–B.5.

Here is the calculation implemented in Lean. On the ambient side,
evaluate the original comparison at \(\theta^{-1}g\). Choose \(v\in X\)
representing the resulting iterated coinvariant **before** collapse.
Collapse and transport give the class of \(T(X(n^{-1})v)\).
On the other side evaluate the comparison of the transported section
at \(pg\). Since \(npg=\theta(n)g\), the iterated coinvariant is now
represented by \(Tv\), giving the class of \(Y(n^{-1})Tv\).
Parabolic covariance and cancellation of the two half moduli on
coinvariant classes convert the value at \(pg\) to the class of
\(Y(p^{-1}n^{-1})Tv\) at \(g\). This agrees with the first calculation
because \(p^{-1}n^{-1}=\theta(n^{-1})\).
