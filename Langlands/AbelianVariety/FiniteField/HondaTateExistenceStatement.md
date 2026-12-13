# Realizing a Weil number over a finite field

Let \(k\) be a finite field of cardinality \(q\). For each complex algebraic
integer \(\alpha\) whose conjugates all have absolute value \(\sqrt q\),
`HondaTateExistenceStatement` asserts that there exists a simple abelian
variety \(A/k\) such that the \(q\)-power Frobenius in
\(\operatorname{End}^0_k(A)\) and \(\alpha\) have the same minimal polynomial
over \(\mathbb Q\). Simplicity means positive dimension and absence of proper
positive-dimensional abelian subvarieties defined over \(k\).

This is the last conjunct of `HondaTateClassificationStatement.{0}` for
each \(k\). It expresses surjectivity of Honda's map \(\Phi_a\) for
\(q=p^a\). The condition `IsWeilQNumber` includes integrality over
\(\mathbb Z\) and imposes weight one at every complex embedding, giving
Honda's equation \(\alpha^\sigma\overline{\alpha^\sigma}=p^a\).
Equality of minimal polynomials records the conjugacy class. The field
in the conclusion is the specified \(k\) itself.

T. Honda, *Isogeny classes of abelian varieties over finite fields*,
Main Theorem and the definition of type \((A_0)\), p. 83 (PDF p. 1),
`honda-1968-isogeny-classes-abelian-varieties`, SHA-256
`107c955a532832b458e822663e6307e46cb7df9caf11479eaaa3b9838f1536a7`.
