# Characters of the torus approximation quotient

`Langlands.Stabilization.Ordinary.Local.ApproximationCharactersStatement`
is the restricted product argument behind Arthur, *A stable trace formula
III*, §8, (8.1), (8.4) and the annihilator calculation on pp. 119–120.

Let \(X\) be an abelian topological group. For each index \(i\) let
\(G_i\) be an abelian topological group with an open subgroup \(K_i\).
Write \(Y=\prod'_i(G_i,K_i)\), with its restricted product topology.
Suppose a subgroup \(D\subset X\times Y\) satisfies
\[
  X\times Y=D\,(X\times\textstyle\prod_i K_i).
\]
In Lean this means that for each \(y\) there exists \(d\in D\) with
\(y_i/d_{2,i}\in K_i\) for every \(i\). For a subset \(W\) of the
index set put
\[
  B=\{y\in Y:\ y_i\in K_i\ \text{for all } i\in W\},\qquad
  S=\operatorname{pr}_1(D\cap(X\times B)),\qquad Q=X/\overline S.
\]

The continuous complex characters of \(Q\) correspond bijectively to
the continuous complex characters of \(X\times Y\) trivial on \(D\),
on \(\{1\}\times\prod_i K_i\) and on every single factor \(G_i\)
for \(i\notin W\). Explicitly, if \(q:X\to Q\) is the projection,
each character \(\varphi\) satisfying these conditions descends to a
unique \(\chi\) satisfying \(\chi(q(x))=\varphi(x,1)\), and each
\(\chi\) has a unique such extension \(\varphi\).

For the torus in Lemma 8.1 take \(X=\dot T_V\) and index \(Y\) by the
places outside \(V\), using the maximal compact subgroups there.
Take \(D\) to be the diagonal rational points and \(W\) to be the
part of Arthur's \(W\) outside \(V\). The displayed decomposition
is (8.1). In (8.4) a rational point can be adjusted to have trivial
components outside \(V\) by elements of
\(\dot R_W^V\dot T(\mathbb A^W)\) exactly when its outside components
belong to \(B\). This gives \(S\) as above. The comparison concerns
characters before their parametrization by Weil cohomology.
