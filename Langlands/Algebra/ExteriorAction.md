# Exterior actions from signed coefficient recursions

Let \(W\) have basis \(b_i\) indexed by a finite linear order \(I\) over a
field \(F\) of characteristic zero. Let \(R\) be an \(F\)-algebra. If linear
endomorphisms \(A_i\) of \(R\) satisfy \(A_i A_j + A_j A_i = 0\) for all
\(i,j\), there exists an algebra map from \(\bigwedge W\) to
\(\operatorname{End}_F(R)\) taking each generator \(b_i\) to \(A_i\).

Consider any left \(\bigwedge W\)-module structure on \(R\) compatible with
its scalar structure and giving these generator actions. Let \(\rho,q:R\to S\)
be algebra maps and \(\kappa:S\simeq\prod_{T\subseteq I}R\) an \(F\)-linear
equivalence. Assume \(c_T\in S\) satisfy \(c_\varnothing=1\) and
\[
 z=\sum_T c_T q(\kappa(z)_T).
\]
Put \(D_T(x)=\kappa(\rho(x))_T\). Suppose \(D_\varnothing\) is the identity
and for every \(i\notin T\) there is a sign \(v_{i,T}\) independent of
\(x\) with \(D_T(A_i x)=v_{i,T}D_{T\cup\{i\}}(x)\).

Then the ordered exterior monomials \(B_T\) act by \(B_T x=u_T D_T(x)\)
for signs \(u_T\) with \(u_\varnothing=1\). If \(R\) is finite-dimensional
over \(F\) and \(D_I(y)\) is a unit of \(R\) for some \(y\), then \(R\)
is free over \(\bigwedge W\).

This algebraic lemma is derived for the cap action in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Proposition 7.5.1, p. 122. In an
expansion of action pullback the composition \(D_T A_i\) comes from
contracting on the first factor. It appends a generator on the right of
the operator product. Keeping the signs allows the basis of coefficients
and the basis of operators to have different multiplication conventions.
The statement does not assert that a particular geometric action supplies
these hypotheses.
