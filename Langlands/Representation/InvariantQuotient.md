# Taking invariants of a tensor quotient

In Corollary 3.8.3 of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, p. 49, the normalization quotient occurs inside a tensor product
with the toral Lie algebra. To compute its invariant dimension by an
index one needs to take the quotient after passing to invariant modules.
`fixedTensorQuotientEquiv` proves the required change in order.

Let \(K\to R\) be a map of commutative rings. Let \(G\) be finite of
order invertible in \(R\), \(f:M\to N\) an equivariant linear map of
\(R\)-representations, and \(V\) a \(K\)-representation. Give every
tensor product the diagonal action and let \(R\) act on the first factor.
The resulting \(R\)-linear equivalence is

\[
 \frac{(N\otimes_K V)^G}
 {\operatorname{im}((M\otimes_K V)^G\to(N\otimes_K V)^G)}
 \simeq
 ((N/\operatorname{im}f)\otimes_K V)^G .
\]

`onInvariants` restricts equivariant maps. If a vector has fixed image,
`invariant_lift` averages the vector over \(G\) to obtain a fixed lift
of that same image. Thus taking invariants preserves surjectivity and
exactness. `invariantQuotientEquiv` applies the first isomorphism theorem
to the restricted quotient map.

`diagonal` uses the tensor map linear over the larger ring, and
`onFixedTensor` restricts the tensor of \(f\) with the identity.
`cokernelAction` is the quotient action, well defined since the range of
\(f\) is stable. To apply the invariant quotient equivalence, it remains
to check exactness and surjectivity after tensoring. Induction on tensors
identifies the underlying maps with right tensoring over \(K\). Right
exactness over \(K\) then supplies both properties.
