# Full orbital matching in Levi product coordinates

`FullOrbitMatchingStatement` supplies the geometric hypotheses used in
`ClassicalLeviComparisonStatement` and `FullClassicalTransferStatement`.
It is a derived sufficient criterion for comparing the full identity
of AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, §1.10 p. 30, with the product calculation in Lemma
6.3.1 pp. 106–107 and the two index divisions in §1.6 pp. 22–23 and
Remark D.2.2 p. 182.

The connected groups are products of \(H_i\) and \(Z_i\), with
orbital families \(O,E\) on common stable parameters. The source
embedding into \(M\) is given by \(\beta\alpha^{-1}\) with values in
the open subgroup \(N\). The target homomorphism \(e\) into
\(\prod_i Y_i\) agrees coordinatewise with the open charts \(\zeta_i\).
Use `cosetTest` at the identity after the two changes of coordinates
on the source (`src`), and `productExtension` on the target (`tgt`).

Let \(s=\mathrm{idx}>0\) and \(t=\prod_i t_i\), with all \(t_i>0\).
For each matching parameter \(\xi\), take full orbital forms
\(S_\xi,T_\xi\) for the full twist and the identity, respectively.
Use the same finite list of stable parameters and coefficients for
both `RationalProductCover` structures. Each cover specifies the
measures, the embedding and twist compatibility, the assignment of
rational classes to copies of each full class, and the individual
weight equalities. Their positive degrees \(p_\xi,q_\xi\) on source
and target must satisfy
\[
 q_\xi t = p_\xi s .
\]
The degrees may vary with \(\xi\). No equality of the source and
target indices is assumed.

For \(u=s/t\), the theorem gives distributions \(A_\xi,D_\xi\)
evaluating the two full forms and linear functionals \(\Lambda_\xi\)
on the connected stable values. Each \(A_\xi\) depends only on the
restriction to \(N\), and
\[
 A_\xi(\mathrm{src}(f))=u\Lambda_\xi(O(f)),\qquad
 D_\xi(\mathrm{tgt}(g))=\Lambda_\xi(E(g)),\qquad ut=s .
\]
Here \(O(f),E(g)\) denote the functions of the stable parameter given
by `productSum`. Thus connected matching implies full matching of
\(\mathrm{src}(f)\) with \(u\,\mathrm{tgt}(g)\). Establishing the
covers and their degree relation for a particular endoscopic datum,
as well as the character identity on full matching tests, are
separate mathematical inputs.
