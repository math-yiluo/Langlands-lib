# Change of cover in the fixed Weil group

Let \(B,C\) be commutative algebras over \(R\) with actions of a group
\(W\) by \(R\)-algebra maps. Let \(X\) be an abelian group with a linear
\(W\)-action over \(\mathbb Z\). An equivariant algebra map \(f:B\to C\)
induces `coverMap`, the natural transformation
\[
 \operatorname{Hom}_W(X,(B\otimes_R A)^\times)
 \longrightarrow \operatorname{Hom}_W(X,(C\otimes_R A)^\times)
\]
on commutative \(R\)-algebras \(A\). It sends every character value
through \(f\otimes 1\). Equivariance follows by checking commutation with
each action on pure tensors. Naturality follows because changing the two
tensor factors in either order gives the same algebra map.

`coverMapHom_bijective` proves bijectivity whenever \(f\otimes 1_A\) is
bijective. The inverse sends the values back by the inverse algebra
isomorphism. Applying the original isomorphism detects the equivariance
of those values. If \(S\otimes_R f\) is bijective for an \(R\)-algebra
\(S\), then `coverTensor_bijective` proves that the criterion holds for
every \(S\)-algebra \(A\). Its proof interchanges the tensor factors and
uses \(A\otimes_S(S\otimes_R B)\simeq A\otimes_R B\) and the corresponding
identification for \(C\). The component isomorphisms give `coverIso` on
the category of \(S\)-algebras. Its forward map is the restriction of
`coverMap`.

This construction gives the change of cover used in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010),
pp. 48–49, §3.8.1 and Proposition 3.8.2, by taking \(f\) to be pullback
along normalization and \(S\) the fraction field. The construction is
independent of representability and applies without finiteness assumptions.
