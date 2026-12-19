# Weil–Deligne determinants in restriction of scalars

`InducedPairFactors` states the determinant identities needed in the p-adic
Artin factor comparison. It is a proposition. This module supplies no proof.

Work over two finite intermediate fields \(E\subseteq L\) in a common
algebraic closure of a p-adic base. For a Weil–Deligne pair \(A=(V,N)\)
on \(W_L\) with continuous underlying representation, `inducedPair` is the
actual induced pair on \(W_E\). `nestedWeilEquiv` identifies the smaller
Weil subgroup inside the larger one. With the right translation action
on equivariant functions, its monodromy is
\((N_{\rm ind}f)(g)=|g|N(f(g))\). The norms on both subgroups restrict
the same base norm.

For any geometric Frobenius lifts, `pairDenominator` uses the determinant
\(D_A(s)=\det(1-q_L^{-s}\Phi_L\mid(\ker N)^{I_L})\).
`quotientValue` uses the determinant
\(Q_A(s)=\det(-q_L^{-s}\Phi_L\mid V^{I_L}/(\ker N)^{I_L})\).
Writing \(B=\operatorname{Ind}_{L/E} A\) and using the corresponding
operators and residue cardinality over \(E\) for \(B\), the three claims
for every complex \(s\) are
\[
 D_B(s)=D_A(s),\qquad D_{B^\vee}(s)=D_{A^\vee}(s),\qquad Q_B(s)=Q_A(s).
\]
These identities retain all zeros of the denominators and allow nonzero
monodromy. They do not require a choice of epsilon system or Haar measures.

The source is AGIKMS, *Local intertwining relations and co-tempered
A-packets*, arXiv:2410.13504v3, Lemma 2.2.2, pp. 40–41, and Remark 2.6.1,
pp. 51–52. This is a derived formulation of the determinant part of
induction. In the Artin gamma expression the two Euler denominators occur
at \(s\) and \(1-s\). The quotient determinant multiplies the ordinary
Weil epsilon factor. Its invariance would leave the extension constant
from induction of the underlying Weil representation as the only
correction. The equalities concern the parameter side alone.
