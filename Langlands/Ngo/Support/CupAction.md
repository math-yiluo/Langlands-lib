# Coefficients of pullback by an action of a proper group

Let \(K\) be separably closed of positive characteristic different from
\(\ell\), let \(G\) be a proper group scheme over \(K\), and let \(G\) act
on a separated finite type \(K\)-scheme \(X\). Use the total cup rings with
scalars from `cupScalar` over \(F=\overline{\mathbf Q}_\ell\). Write
\(V=H^1_c(G,F)\) and use the proper comparison to view it in \(H^*(G,F)\).
Assume an exterior algebra presentation \(e:\bigwedge V\simeq H^*(G,F)\)
inducing this inclusion on generators. Assume also that every such generator
is primitive, meaning that its pullback along multiplication is the sum of
its pullbacks along the two projections of \(G\times G\).

Use separated finite type realizations of \(G\times G\) and
\(Z=G\times X\) with their pullback squares over the point. Write \(p,q\)
for the projections of \(Z\), and \(a:Z\to X\) for the action. Fix a basis
of \(V\) indexed by a finite linear order \(I\) with exterior monomials
\(B_J\). There is a linear equivalence \(\kappa\) from \(H^*(Z,F)\) to
tuples in \(H^*(X,F)\) satisfying
\[
 z=\sum_{J\subseteq I}p^*e(B_J)\,q^*(\kappa(z)_J).
\]
Define \(D_J(x)=\kappa(a^*x)_J\). Then \(D_\varnothing=1\) as an operator,
the singleton operators pairwise anticommute, and for \(i\notin J\)
there is a sign independent of \(x\) such that
\(D_J D_{\{i\}}=\pm D_{J\cup\{i\}}\). The operator \(D_J\) takes degree
\(n\) into degree \(n-|J|\) for any grading realizing the homogeneous cup
groups via their canonical inclusions.

This formulation is derived for the exterior action in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Proposition 7.5.1, p. 122. It
expresses composition through the action law on the triple product. It
concerns ordinary cup cohomology and leaves the comparison with the Tate
module cap action separate.
