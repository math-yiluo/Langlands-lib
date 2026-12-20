# Coefficients of an action under translation in the first factor

Let \(V\) be a vector space over a field \(F\) with a basis indexed by a
finite linear order \(I\). Write \(a_i=\iota(b_i)\) and \(B_J\) for the
ordered basis monomials in \(\bigwedge V\). Take \(F\)-algebras \(R,S,T\)
and algebra maps
\[
 p:\bigwedge V\to S,\quad q,\rho:R\to S,\qquad
 P:\bigwedge V\to T,\quad Q,\Delta,\theta:S\to T.
\]
Suppose two linear equivalences \(\kappa:S\simeq\prod_{J\subseteq I}R\) and
\(\mu:T\simeq\prod_{J\subseteq I}S\) give the expansions
\[
 z=\sum_J p(B_J)q(\kappa(z)_J),\qquad t=\sum_J P(B_J)Q(\mu(t)_J).
\]
Suppose ring maps \(e:S\to R\) and \(E:T\to S\) kill every \(p(a_i)\) and
\(P(a_i)\), respectively, and satisfy
\(eq=e\rho=\mathrm{id}_R\) and \(EQ=E\Delta=\mathrm{id}_S\).
Here juxtaposition of maps means composition. Assume \(Q(p(a_j))\)
anticommutes with \(P(a_i)\) for every \(i,j\), and
\[
 \Delta(p(a_j))=P(a_j)+Q(p(a_j)),\quad \Delta q=Qq,\quad
 \theta p=P,\quad \theta q=Q\rho,\quad \Delta\rho=\theta\rho.
\]

Define \(D_J x=\kappa(\rho(x))_J\) and \(A_i=D_{\{i\}}\). Then
\(D_\varnothing=\mathrm{id}_R\) and \(A_iA_j+A_jA_i=0\). For each
\(i\notin J\) there is a sign \(u\) depending only on \(i,J\) such that
\(D_J(A_i x)=uD_{J\cup\{i\}}x\) for all \(x\).

This is an algebraic step toward the exterior action in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Proposition 7.5.1, p. 122. The
intended rings are the cohomology of \(X\), \(G\times X\) and
\(G\times(G\times X)\). Here \(\rho\) models pullback by an action,
\(\Delta\) by \((g,(h,x))\mapsto(gh,x)\), and \(\theta\) by
\((g,(h,x))\mapsto(g,hx)\). The equality of the composites expresses the
action law. The hypotheses abstract these maps and the two Künneth
expansions. This statement is independent of the geometric realization.
