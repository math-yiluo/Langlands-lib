# Reversing the coefficient action in a Lang equation

`langTransport` proves [LangTransportStatement](LangTransport.md). The hypothesis is surjectivity of \(y\mapsto y^{-1}\sigma^n(y)\) on the model's \(B\)-points. The conclusion solves \(a\,\tau^n(b)=b\) inside the extended integral subgroup for every \(a\) in that subgroup. The argument applies to each \(n\in\mathbb N\), including zero.

In `reverseLang`, let \(j:P\to Q\) be a group homomorphism, \(\alpha\) an endomorphism of \(P\), and \(\beta:Q\to Q\) a function. Suppose \(\beta j\alpha=j\). Then \(\beta^n j\alpha^n=j\) by induction. Assuming Lang surjectivity for \(\alpha^n\), take \(x\in P\) and solve
\[
  y^{-1}\alpha^n(y)=x^{-1}.
\]
With \(z=\alpha^n(y^{-1})\), we have \(x y^{-1}=z\). It follows that \(j(x)\beta^n(j(z))=j(z)\). This order of the factors works in a noncommutative group.

Apply this calculation to the points of the model over \(B\) and \(L\), using the map \(B\to L\) obtained from \(e:B\simeq A\). Functoriality gives the relation on points from the assumed relation on coefficients. The inverse of \(e\) lets us start with any point over \(A\), and \(e\) takes the solution back to an \(A\)-point.

To reach the integral subgroup, `modelPointEquiv` composes `baseChangeCoeffEquiv` with `genericModelPointEquiv`. The latter agrees on underlying scheme morphisms with transport along the generic isomorphism followed by `Lie.affineBaseChangeEquiv`. This gives multiplicativity and compatibility with coefficient conjugation. By `mem_baseChange_coefficientIntegralPoints_iff`, membership in the extended integral subgroup is exactly membership in the image of the \(A\)-points in the \(L\)-points of the model. The proof transports both the solution and its equation back through this equivalence.

The change of Frobenius convention connects the Lang vanishing in Ngô, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Lemma 8.2.4 (printed p. 143), with the order of the factors in \(p\sigma(m)=m\) used in Proposition 8.2.5 (p. 144). In that application the action written \(\sigma\) in Ngô corresponds to \(\tau\) here, the inverse on the image of \(B\) of the coefficient action in the Lang hypothesis.
