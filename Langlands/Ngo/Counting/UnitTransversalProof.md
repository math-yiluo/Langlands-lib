# Finite double coset representatives from twisted isomorphism classes

`Langlands.Ngo.Counting.unitTransversal` proves `UnitTransversalStatement`.
The finite skeleton of the twisted groupoid is an input, motivated by the
finiteness discussion in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§8.2.3, p. 143. The proof extracts a finite set of double coset representatives
as in the proof of Proposition 8.2.5, pp. 145–146. It uses no measure or
finiteness assumption on automorphism groups.

Write \(H=G_x\). For each \(g\) with \(g^{-1}\cdot x\in U\), apply the inverse
of the given bijection to \(gK\) to get a point \(m_g\) fixed by \(p\tau\).
Label \(g\) by the isomorphism class of \((m_g,p)\) in the skeleton.
The labels of \(g\) and \(s\) agree exactly when
\[
  \exists a\in H,\quad s^{-1}ag\in K.
\]
Indeed, an isomorphism between the pairs has a label \(h\) satisfying
\(hp\sigma(h)^{-1}=p\), so the image hypothesis lifts it to \(a\in H\).
The action comparison takes \(h\cdot m_g=m_s\) to \(agK=sK\).
Conversely such an \(a\) supplies an arrow labelled \(\rho(a)\) between
the pairs, and every arrow is invertible. By `mem_cosetImage_iff`, the
displayed condition says that \(Hg\) lies in the image of \(sK\) in
\(H\backslash G\).

Choose a representative for each label in the finite range. By
`cosetImage_eq_or_disjoint`, two chosen coset images are equal or disjoint.
Equality forces equal labels and hence the same chosen representative.
Each supported element is covered by the image associated to its label.
Conversely, if \(s\) is chosen and \(k=s^{-1}ag\in K\) with \(a\in H\), then
\(g^{-1}\cdot x=k^{-1}\cdot(s^{-1}\cdot x)\in U\) by \(K\)-stability.
This proves both clauses of `IsUnitTransversal`, including when the label
range is empty.
