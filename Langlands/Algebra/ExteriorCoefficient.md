# Contractions in an exterior expansion

Let \(F\) be a field and \(b\) a basis of an \(F\)-vector space \(V\)
indexed by a finite linear order \(I\). Write \(B_T\) for the ordered
exterior basis monomial indexed by \(T\subseteq I\). For \(F\)-algebras
\(R,S\) take algebra maps \(p:\bigwedge V\to S\), \(q:R\to S\) and a
linear equivalence \(\kappa:S\to\prod_{T\subseteq I} R\) giving
\[
 x=\sum_T p(B_T)\,q(\kappa(x)_T).
\]
Put \(a_j=p(\iota(b_j))\). Assume \(F\)-linear maps \(D_i:S\to S\)
kill \(q(R)\) and satisfy
\[
 D_i(a_j x)+a_j D_i(x)=\delta_{ij}x.
\]

`ExteriorCoefficientStatement` says that \(D_iD_j+D_jD_i=0\) for all
\(i,j\) and that \(\kappa(D_i x)_\varnothing=\kappa(x)_{\{i\}}\).
More generally, for \(i\notin T\) there is a sign \(u\in\mathbf Z^\times\),
independent of \(x\), such that
\[
 \kappa(D_i x)_T=u\,\kappa(x)_{T\cup\{i\}}.
\]

This is an algebraic calculation for the exterior module in Ngô, *Le
lemme fondamental pour les algèbres de Lie*, Proposition 7.5.1, p. 122.
In a Künneth expansion along the group factor, successive contractions
pick out higher exterior coefficients. Retaining the sign allows for
the order of the generators in a composite of operators.
