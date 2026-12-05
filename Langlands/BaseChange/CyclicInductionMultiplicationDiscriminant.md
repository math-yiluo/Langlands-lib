# The positive cyclic-induction factor for field multiplication

Let \(F\subseteq E\subseteq K\) be a tower of finite separable extensions
with \(F\) a non-archimedean local field. For \(a\in K^\times\) generating
\(K/F\), write \(m_a\) for multiplication by \(a\) on the \(E\)-space \(K\).
The basis of \(K/E\) presents \(m_a\) as `multiplicationMatrix`. The
basis of \(E/F\) specifies `restrictionEmbedding`.

For \(A\in\{F,E\}\), let \(p_A(T)\) be the minimal polynomial of \(a\)
over \(A\) and put

\[
q_A(a)=\frac{p_A'(a)}{a^{[K:A]-1}}.
\]

`normalizedMinpolyDerivative` defines \(q_A(a)\).
`cyclicInductionMultiplicationDiscriminant` proves

\[
\Delta^{H,1}_G(m_a)
  =\sqrt{\left|N_{K/F}\bigl(q_F(a)/q_E(a)\bigr)\right|_F},
\]

where \(|\cdot|_F\) is the residue-normalized absolute value.
The statement takes the generator condition over both base fields
explicitly. It requires separability and works for any choices of bases.

## Proof

For a splitting field \(L\) of \(p_A\), the power basis identifies the
embeddings \(K\to L\) over \(A\) with the distinct roots of \(p_A\).
For each such embedding \(\sigma\), split off the factor
\(T-\sigma(a)\), differentiate, and evaluate at \(\sigma(a)\). This yields

\[
\sigma(q_A(a))=\prod_{\tau\ne\sigma}
  \left(1-\frac{\tau(a)}{\sigma(a)}\right).
\]

This is `map_normalizedMinpolyDerivative_eq_prod`. Over an algebraic
closure, the matrix of multiplication and the diagonal matrix of the
images of \(a\) have the same separable characteristic polynomial.
The proof uses the power-basis characteristic-polynomial formula and
conjugacy within that characteristic-polynomial fiber.
The Weyl discriminant of the diagonal matrix multiplies the displayed
products over \(\sigma\), which is the norm \(N_{K/A}(q_A(a))\).

The tower basis identifies the restriction matrix of \(m_a\) with
multiplication on the \(F\)-space \(K\). Apply the discriminant formula
over \(F\) and \(E\) in `inductionTransferFactorOne`. Norm transitivity
and multiplicativity of \(|\cdot|_F\) give the formula.

## Sources

- J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
  linéaires: un lemme fondamental*, Canadian Journal of Mathematics 43
  (1991), VII 3 (i), printed p. 888. The proof of the first factor identity
  expresses the transfer factor by relative root differences. The
  normalized derivative groups the factors having one fixed denominator.
- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  non-archimedean fields)*, Duke Mathematical Journal 78 (1995), §3.2,
  printed pp. 139–140. The formula uses their ratio of Weyl discriminants.
